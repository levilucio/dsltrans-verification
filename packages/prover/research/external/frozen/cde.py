"""Finite pilot for controlled English. Run in a directory separate from the prover."""

import argparse
import csv
import json
from pathlib import Path
from functools import lru_cache

from lark import Lark

HERE = Path(__file__).resolve().parent
LEX = json.loads((HERE / "domains.json").read_text())


def rows(name):
    with (HERE / name).open(encoding="utf8") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


@lru_cache(None)
def grammar(domain):
    d = LEX[domain]
    entries = dict(
        SRC=d["source"],
        DST=d["target"] | d["plurals"],
        RESULT=[d["result"]],
        SOURCE_VERB=d["conditions"],
        TARGET_VERB=d["links"],
        ADJECTIVE=d["adjectives"],
    )
    code = (HERE / "grammar.lark").read_text()
    for slot, words in entries.items():
        choices = " | ".join(
            json.dumps(w) for w in sorted(words, key=len, reverse=True)
        )
        code += slot + ": " + (choices or "/(?!x)x/") + "\n"
    return Lark(code, parser="lalr", lexer="contextual")


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def relation(d, field, verb, cls, other):
    require(
        cls + " " + other in d[field + "_types"][verb], f"Invalid: {cls} {verb} {other}"
    )
    entries = d[field]
    val = entries[verb]
    if isinstance(val, dict):
        require(cls in val, f"{cls} cannot use {verb}")
        return val[cls]
    return val


def oriented(v, x, y):
    return [v[1:], y, x] if v.startswith("~") else [v, x, y]


def quant(q):
    if q.data == "absent":
        return "absent", 0
    n = str(q.children[0])
    return str(q.data), int({"one": "1", "two": "2", "three": "3"}.get(n, n))


def compile_sentence(domain, sentence):
    d = LEX[domain]
    tree = grammar(domain).parse(" ".join(sentence.split())).children[0]
    src = {}
    dst = {}
    traces = []
    links = []
    filters = {}
    base = []
    tests = []

    def anchor(x, y):
        require(x in dst and y in src, f"Unknown role in {x} for {y}")
        require(
            src[y] + " " + dst[x] in d["correspondence"],
            f"No correspondence from {src[y]} to {dst[x]}",
        )
        traces.append([x, y])

    def declare(name, role, *targets):
        require(role not in src and role not in dst, "Redeclared role " + role)
        dst[role] = d["target"][name]
        for y in targets:
            anchor(role, y)
        return role

    def endpoint(node):
        if node.data == "use":
            role = str(node.children[0])
            require(role in dst, "Unbound target role " + role)
            return role
        article, phrase = node.children
        noun, x, *origins = map(str, phrase.children)
        require(noun in d["target"], "Auxiliaries need singular nouns")
        require(
            (article == "another") == (d["target"][noun] in dst.values()),
            "Use another for a new object of the same target type",
        )
        return declare(noun, x, *origins)

    def conditions(part, partition=False):
        result = []
        for c in part.children:
            x, w, *rest = map(str, c.children)
            require(x in src, "Unbound input " + x)
            if c.data == "source_filter":
                cls, attr, value = d["adjectives"][w]
                require(
                    not partition and src[x] == cls and x not in filters,
                    "Invalid or repeated input filter",
                )
                filters[x] = [attr, value]
            else:
                y = rest[0]
                require(y in src, "Unbound input " + y)
                v = relation(d, "conditions", w, src[x], src[y])
                require(
                    not partition or not v.startswith("!"),
                    "Conditional needs positive direct links",
                )
                result.append([v.startswith("!"), *oriented(v.removeprefix("!"), x, y)])
        return result

    if tree.data == "simple":
        noun, q, other = tree.children
        src["X"] = d["source"][noun]
        op, n = quant(q)
        require(other in d["plurals" if n > 1 else "target"], "Check noun number")
        dst["Y"] = (d["plurals"] | d["target"])[other]
        root = "Y"
        anchor("Y", "X")
    else:
        scope, *cond, outcome = tree.children
        roles, *where = scope.children
        for role in roles.children:
            *markers, noun, x = map(str, role.children)
            require(
                bool(markers) == (d["source"][noun] in src.values()),
                "Use another for a new object of the same source type",
            )
            require(x not in src, "Redeclared role " + x)
            src[x] = d["source"][noun]
        if where:
            base = conditions(where[0])
        if cond:
            tests = conditions(cond[0], True)
        _, q, head, *facts = outcome.children
        op, n = quant(q)
        require(not tests or n > 0, "An otherwise clause requires a positive count")
        noun, root, *origins = map(str, head.children)
        require(noun in d["plurals" if n > 1 else "target"], "Check noun number")
        dst[root] = (d["target"] | d["plurals"])[noun]
        require(root not in src, "Source name reused in output")
        for x in origins:
            anchor(root, x)
        for f in facts:
            if f.data == "trace":
                anchor(*map(str, f.children))
                continue
            left, verb, right = f.children
            a = endpoint(left)
            b = endpoint(right)
            v = relation(d, "links", verb, dst[a], dst[b])
            if isinstance(v, list):
                cls, rel1, rel2 = v
                arc = "aux" + str(len(dst))
                dst[arc] = cls
                links.extend([[rel1, arc, a], [rel2, arc, b]])
            else:
                links.append(oriented(v, a, b))
    require(traces, "An output must be anchored to the source")

    def obligation(guards, mode, k):
        present = [edge[1:] for edge in guards if not edge[0]]
        missing = [edge[1:] for edge in guards if edge[0]]
        require(not any(l in missing for l in present), "Contradictory guard")
        return dict(
            source=src,
            filters=filters,
            required=present,
            excluded=missing,
            quantifier=mode,
            k=k,
            root=None if mode == "absent" else root,
            target=dst,
            links=links,
            traces=traces,
        )

    return [obligation(base + tests, op, n)] + [
        obligation(base + [[True, *t[1:]]], "absent", 0) for t in tests
    ]


def render(name, g):
    def cond(x):
        if x not in g["filters"]:
            return ""
        attr, val = g["filters"][x]
        return " where " + x + "." + attr + " == " + json.dumps(val)

    def links(kind, prefix, lead):
        return [
            f"        {lead}{prefix}{i} : {rel} -- {x}.{y}"
            for i, (rel, x, y) in enumerate(g[kind])
        ]

    lines = ["property " + name + " {", "    precondition {"]
    lines += [f"        any {x} : {cls}" + cond(x) for x, cls in g["source"].items()]
    lines += links("required", "i", "direct ") + ["    }"]
    if g["excluded"]:
        lines += ["    without {"] + links("excluded", "n", "direct ") + ["    }"]
    count = g["quantifier"] + (" " + str(g["k"]) + " " + g["root"] if g["root"] else "")
    lines += ["    postcondition " + count + " {"]
    lines += [f"        {x} : {cls}" for x, cls in g["target"].items()]
    lines += links("links", "o", "")
    lines += [f"        {x} <--trace-- {y}" for x, y in g["traces"]]
    return "\n".join(lines + ["    }", "}"]) + "\n"


def generate():
    data = {r["id"]: r for r in rows("english.tsv")}
    from collections import defaultdict

    files = defaultdict(list)
    ir = {}
    for r in rows("controlled.tsv"):
        code = r["id"]
        domain = data[code.rstrip("ab")]["domain"]
        clauses = compile_sentence(domain, r["controlled"])
        for i, g in enumerate(clauses, 1):
            name = "CDE" + code + "Part" + str(i)
            ir[name] = {"id": code, "domain": domain, "pattern": g}
            files[domain].append("// " + r["controlled"] + "\n" + render(name, g))
    folder = HERE / "generated"
    folder.mkdir(exist_ok=True)
    for domain, blocks in files.items():
        (folder / (domain + ".dslt")).write_text("\n".join(blocks))
    (folder / "patterns.json").write_text(json.dumps(ir, indent=2) + "\n")
    print(
        len(data),
        "English requirements,",
        len(rows("controlled.tsv")),
        "controlled sentences,",
        len(ir),
        "contracts",
    )
    return ir


def controls(prover):
    # Independent example models. Some contracts need visitors or parallel edges.
    import sys

    sys.path.insert(0, str(prover / "scripts"))
    from run_absence import examples
    from requirement_cases import cases
    from collections import defaultdict

    models = defaultdict(list)
    for name, m in examples():
        if name == "simplepdl2tina":
            for key in ("r1", "r2"):
                m.ensure_node(key, "Resource")
                m.add_edge("resources", "p", key)
        models[name].append(("fixture", m))
    for c in cases():
        if c.name[:3] in ("D01", "D03", "D10", "U03", "U09", "U10"):
            models[c.domain].append((c.name, c.witness()))
    return models


def verify(ir, repo):
    import sys

    prover = Path(repo).resolve() / "packages/prover"
    sys.path.insert(0, str(prover / "src"))
    from dsltrans.parser import parse_dsltrans
    from dsltrans.smt_direct import SMTDirectVerifier, SMTDirectConfig
    from dsltrans.counting import validate_contract
    from dsltrans.certificates import _valid, _check

    models = controls(prover)
    results = []
    for f in sorted((HERE / "generated").glob("*.dslt")):
        base = (prover / "examples" / (f.stem + "_concrete.dslt")).read_text()
        spec = parse_dsltrans(base + "\n" + f.read_text())
        for p in spec.properties[len(parse_dsltrans(base).properties) :]:
            t = spec.transformations[0]
            validate_contract(t, p)
            if f.stem == "bpmn2petri":
                status, reason = (
                    "WITHHELD",
                    "Conflicting containment requirements. No legal input for these patterns.",
                )
            else:
                r = SMTDirectVerifier(
                    spec, SMTDirectConfig(timeout_ms=10000)
                ).verify_property(p)
                status, reason = r.result.name, r.message
                if status == "VIOLATED":
                    require(r.counterexample, "Missing replay")
                    reason += " / " + r.counterexample["reason"]
            print(p.name, status, reason[:60])
            active = []
            if status in ("HOLDS", "VIOLATED"):
                for label, model in models[f.stem]:
                    require(_valid(t.source_metamodel, model), label + " invalid")
                    ctrl = _check(t, model, p)
                    if ctrl.checked_pre_matches and ctrl.status.upper() == status:
                        active.append(label + "(" + str(ctrl.checked_pre_matches) + ")")
                require(active, "No activating control for " + p.name)
            results.append([f.stem, p.name, status, reason, ", ".join(active)])
    require(sorted(r[1] for r in results) == sorted(ir), "Missing generated contract")
    with (HERE / "results.csv").open("w", newline="") as stream:
        csv.writer(stream, lineterminator="\n").writerows(
            [
                ["domain", "contract", "result", "reason", "agreeing_active_fixtures"],
                *results,
            ]
        )


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument(
        "--repo",
        help="Path to a local DSLTrans checkout for optional validation and solver runs",
    )
    cli.add_argument("--domain", choices=sorted(LEX))
    cli.add_argument("--sentence")
    args = cli.parse_args()
    if args.sentence:
        if not args.domain or args.repo:
            cli.error("Use --domain and --sentence together without --repo")
        for i, g in enumerate(compile_sentence(args.domain, args.sentence), 1):
            print(render("ExamplePart" + str(i), g))
    else:
        if args.domain:
            cli.error("Missing --sentence")
        patterns = generate()
        if args.repo:
            verify(patterns, args.repo)
