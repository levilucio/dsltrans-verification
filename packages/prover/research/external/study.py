"""Reproduce the external CDSE evaluation. See README.md."""

import argparse
import csv
import hashlib
import json
import sys
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = HERE / "results"
OUT.mkdir(exist_ok=True)
sys.path.insert(0, str(HERE / "frozen"))
import cde

checksums = {
    "cde.py": "bca53f47f5df4c7701881e8d7791055d2e8c369b982f2221bcb0722b580a8cf4",
    "grammar.lark": "aec3694f0770a64d55e26548dc4cb91bc316d614addaf0577ce8283a1ae7ac21",
    "domains.json": "804caa6726133c2951b68164c34773d91bd2780dd6b6a9336be3016596f1ac4b",
}
for f, h in checksums.items():
    assert hashlib.sha256((HERE / "frozen" / f).read_bytes()).hexdigest() == h


def load():
    items = {}
    for line in (HERE / "corpus.txt").read_text().splitlines():
        if "|" in line:
            key, locator, english, grade, comment = line.split("|")
            assert key not in items
            items[key] = dict(
                locator=locator,
                english=english,
                grade=grade,
                comment=comment,
                controlled=[],
            )
        elif line.strip():
            items[key]["controlled"].append(line)
    return items


def lex(
    result, source, target, correspondence, conditions=None, links=None, adjectives=None
):
    def terms(d):
        return {k: v[0] for k, v in (d or {}).items()}

    def types(d):
        return {k: [v[1]] for k, v in (d or {}).items()}

    return dict(
        result=result,
        source=source,
        target=target,
        correspondence=correspondence,
        conditions=terms(conditions),
        conditions_types=types(conditions),
        links=terms(links),
        links_types=types(links),
        adjectives=adjectives or {},
        plurals={},
    )


D = {
    "F": lex(
        "directory",
        {"family": "Family", "member": "Member"},
        {"man": "Man", "woman": "Woman", "person": "Person"},
        ["Member Person", "Member Woman", "Member Man"],
        {
            "has " + k: [k, "Family Member"]
            for k in ["father", "mother", "son", "daughter"]
        },
    ),
    "P": lex(
        "chart",
        {"place": "Place", "transition": "Transition", "net": "Net"},
        {
            "basic state": "Basic",
            "OR state": "OrState",
            "hyperedge": "HyperEdge",
            "state": "State",
            "statechart": "Statechart",
        },
        ["Place Basic", "Place OrState", "Transition HyperEdge", "Net Statechart"],
        conditions={"includes": ["places", "Net Place"]},
        links={"contains": ["contains", "OrState State"]},
    ),
    "S": cde.LEX["simplepdl2tina"]
    | {
        "source": cde.LEX["simplepdl2tina"]["source"] | {"process": "Process"},
        "target": cde.LEX["simplepdl2tina"]["target"] | {"net": "Net"},
        "correspondence": cde.LEX["simplepdl2tina"]["correspondence"] + ["Process Net"],
    },
    "G": lex(
        "graph",
        {"edge": "Edge", "node": "Node"},
        {"arc": "Arc", "vertex": "Vertex"},
        ["Edge Arc", "Node Vertex"],
        {"starts at": ["src", "Edge Node"], "ends at": ["dst", "Edge Node"]},
        {"starts at": ["src", "Arc Vertex"], "ends at": ["dst", "Arc Vertex"]},
    ),
    "R": lex(
        "graph",
        {"row": "Row", "cell": "Cell"},
        {"literal triple": "LiteralTriple", "type triple": "TypeTriple"},
        ["Cell LiteralTriple", "Row TypeTriple"],
        adjectives={
            "is populated": ["Cell", "isNull", False],
            "is null": ["Cell", "isNull", True],
        },
    ),
}
D["P"]["links_types"]["contains"].append("OrState Basic")
# No implementations for these three domains. Empty bodies serve only to parse typed contracts.
schemas = {
    "P": """metamodel Input { class Net {} class Place {} class Transition {} containment assoc places : Net[1] -- Place[0..*] }
metamodel Output { abstract class State {} class Basic extends State {} class OrState extends State {} class HyperEdge extends State {} class Statechart {}
containment assoc contains : OrState[0..1] -- State[0..*] }
transformation SchemaOnly : Input -> Output {}
""",
    "G": """metamodel Input { class Edge {} class Node {}
assoc src : Edge[0..*] -- Node[1]
assoc dst : Edge[0..*] -- Node[1] }
metamodel Output { class Arc {} class Vertex {}
assoc src : Arc[0..*] -- Vertex[1]
assoc dst : Arc[0..*] -- Vertex[1] }
transformation SchemaOnly : Input -> Output {}
""",
    "R": """metamodel Input { class Row {} class Cell { isNull: Bool } }
metamodel Output { class TypeTriple {} class LiteralTriple {} }
transformation SchemaOnly : Input -> Output {}
""",
}
names = {"F": "persons", "S": "simplepdl2tina"}


def save(file, headers, rows):
    with (OUT / file).open("w", newline="") as stream:
        writer = csv.writer(stream, lineterminator="\n")
        writer.writerow(headers)
        writer.writerows(rows)


def compile_all():
    cde.LEX.update(D)
    (OUT / "dictionaries.json").write_text(json.dumps(D, indent=2) + "\n")
    items = load()
    index, blocks = {}, defaultdict(list)
    for k, item in items.items():
        assert bool(item["controlled"]) == (item["grade"] != "Open")
        for i, s in enumerate(item["controlled"], 1):
            for j, g in enumerate(cde.compile_sentence(k[0], s), 1):
                name = f"External{k}S{i}C{j}"
                index[name] = {"key": k, "sentence": s, "pattern": g}
                blocks[k[0]].append("// " + s + "\n" + cde.render(name, g))
    (OUT / "patterns.json").write_text(json.dumps(index, indent=2) + "\n")
    for d, ls in blocks.items():
        (OUT / (d + ".dslt")).write_text(schemas.get(d, "") + "\n".join(ls))
    save(
        "inventory.csv",
        [
            "id",
            "source_location",
            "paraphrase",
            "assessment",
            "controlled_english",
            "scope",
        ],
        [
            [
                k,
                v["locator"],
                v["english"],
                v["grade"],
                "\n".join(v["controlled"]),
                v["comment"],
            ]
            for k, v in items.items()
        ],
    )
    print(
        len(items),
        "units",
        Counter(x["grade"] for x in items.values()),
        len(index),
        "contracts",
    )
    return index


def configure(path):
    global check, valid, Model, verify, config
    pro = Path(path).resolve() / "packages/prover"
    sys.path.insert(0, str(pro / "src"))
    from dsltrans.certificates import _valid
    from dsltrans.concrete_model import ConcreteModel
    from dsltrans.concrete_property_checker import check_property_concrete
    from dsltrans.counting import validate_contract
    from dsltrans.parser import parse_dsltrans
    from dsltrans.smt_direct import SMTDirectConfig, SMTDirectVerifier

    check, valid, Model, verify, config = (
        check_property_concrete,
        _valid,
        ConcreteModel,
        SMTDirectVerifier,
        SMTDirectConfig,
    )
    for d in D:
        base = (
            (pro / "examples" / (names[d] + "_concrete.dslt")).read_text()
            if d in names
            else ""
        )
        spec = parse_dsltrans(base + "\n" + (OUT / (d + ".dslt")).read_text())
        specs[d] = spec
        for p in spec.properties:
            if p.name not in index:
                continue
            validate_contract(spec.transformations[0], p)
            props[index[p.name]["key"]].append(p)
    assert sorted(p.name for ls in props.values() for p in ls) == sorted(index)
    print("Parsed and type-checked", len(index))


def model(nodes, edges=(), traces=()):
    m = Model()
    for k, t in nodes.items():
        m.ensure_node(k, t)
    for e in edges:
        m.add_edge(*e)
    for a, b in traces:
        m.add_trace(a, b)
    return m


def outcomes(key, src, dst):
    t = specs[key[0]].transformations[0]
    return [check(t, src, dst, dst.traces, p) for p in props[key]]


def matches(key, src, dst):
    rr = outcomes(key, src, dst)
    assert rr and all(
        r.status in ("holds", "violated", "precondition_never_matched") for r in rr
    )
    return [r.status != "violated" for r in rr]


specs, props = {}, defaultdict(list)


def probe():
    from lark.exceptions import UnexpectedToken

    for s in load()["P3"]["controlled"]:
        raw = s.replace("net N and place P where N includes P", "place P")
        try:
            cde.compile_sentence("P", raw)
        except UnexpectedToken as e:
            assert str(e.token) == "the"
        else:
            raise AssertionError("Expected the pilot comma ambiguity")


def solver_runs():
    from dsltrans.certificates import _check

    fixtures = defaultdict(list)
    for label, edges in [
        (
            "one family",
            [
                ("father", "f", "a"),
                ("mother", "f", "b"),
                ("son", "f", "c"),
                ("daughter", "f", "d"),
            ],
        ),
        ("duplicate role", [("father", "f", "a"), ("son", "f", "a")]),
        ("unattached", []),
    ]:
        members = sorted(set(e[-1] for e in edges) | {"a"})
        m = model(
            {"m": "Model", "h": "Households", "f": "Family"}
            | {x: "Member" for x in members},
            [("root", "m", "h"), ("have", "h", "f")]
            + [("members", "h", x) for x in members]
            + edges,
        )
        for x in members:
            m.set_attr(
                x, "role", next((e[0].capitalize() for e in edges if e[-1] == x), "Son")
            )
            m.set_attr(x, "isActive", True)
            m.set_attr(x, "roleTag", "member")
        fixtures["F"].append((label, m))
    for label, last in [("ordinary", "b"), ("self dependency", "a")]:
        m = model(
            {
                "m": "Model",
                "p": "Process",
                "a": "WorkDefinition",
                "b": "WorkDefinition",
                "s": "WorkSequence",
            },
            [
                ("root", "m", "p"),
                ("works", "p", "a"),
                ("works", "p", "b"),
                ("sequences", "p", "s"),
                ("predecessor", "s", "a"),
                ("successor", "s", last),
            ],
        )
        for k in "ab":
            m.set_attr(k, "isComposite", False)
        fixtures["S"].append((label, m))
    rows = []
    concrete = []
    for d, ls in fixtures.items():
        spec = specs[d]
        t = spec.transformations[0]
        for k, contracts in props.items():
            if k[0] != d:
                continue
            for p in contracts:
                r = verify(spec, config(timeout_ms=10000)).verify_property(p)
                rows.append([k, p.name, r.result.name, r.message])
                for label, m in ls:
                    # The certificate validator has no domain for an unrestricted string.
                    if d == "S":
                        assert valid(t.source_metamodel, m)
                    ctrl = _check(t, m, p)
                    concrete.append(
                        [k, p.name, label, ctrl.status, ctrl.checked_pre_matches]
                    )
                    assert not (r.result.name == "HOLDS" and ctrl.status == "violated")
    save("verifier.csv", ["id", "property", "verdict", "reason"], rows)
    save(
        "fixtures.csv",
        ["id", "property", "fixture", "concrete_result", "prematches"],
        concrete,
    )
    print(Counter(r[2] for r in rows))


def compare(simple_base):
    table = []

    def record(task, case, expected, weak, full):
        table.append([task, case, int(expected), int(weak), int(full)])
        assert full == expected, (task, case)

    # S2. Additional adversarial reading. Use only a local graph projection.
    from dsltrans.counting import validate_contract
    from dsltrans.parser import parse_dsltrans

    naive = "Each work definition shall correspond to exactly 4 places."
    text = cde.render("NaiveTotal", cde.compile_sentence("S", naive)[0])
    (OUT / "alternative.txt").write_text("// " + naive + "\n" + text)
    t = specs["S"].transformations[0]
    prop = parse_dsltrans(simple_base + "\n" + text).properties[-1]
    validate_contract(t, prop)
    src = model(
        {"m": "Model", "p": "Process", "w": "WorkDefinition"},
        [("root", "m", "p"), ("works", "p", "w")],
    )
    src.set_attr("w", "isComposite", False)
    assert valid(t.source_metamodel, src)
    for roles in ["ABCD", "ABCC", "ABCD12345", "ABC12345", "ABC"]:
        ids = [str(i) for i in range(len(roles))]
        dst = model(
            {"n": "Net"} | {x: "Place" for x in ids},
            [("places", "n", x) for x in ids],
            [("w", x) for x in ids],
        )
        assert valid(t.target_metamodel, dst)
        gold = all(roles.count(x) == 1 for x in "ABCD")
        basic = check(t, src, dst, dst.traces, prop)
        assert basic.checked_pre_matches == 1 and (basic.status == "holds") == (
            len(ids) == 4
        )
        weaker = all(matches("S2", src, dst))
        assert weaker == (len(ids) >= 4)
        table.append(["S2-exact", roles, int(gold), int(basic.status == "holds"), ""])
        table.append(["S2-lower", roles, int(gold), int(weaker), ""])
    # P2. Enumerate every binary relation from two places to two OR states.
    src = model(
        {"n": "Net", "p": "Place", "q": "Place"}, [("places", "n", x) for x in "pq"]
    )
    for bits in product([0, 1], repeat=4):
        relation = {pair for pair, b in zip(product("pq", "uv"), bits) if b}
        dst = model({"u": "OrState", "v": "OrState"}, traces=relation)
        assert valid(specs["P"].transformations[0].target_metamodel, dst)
        a, b = matches("P2", src, dst)
        oracle = relation in ({("p", "u"), ("q", "v")}, {("p", "v"), ("q", "u")})
        record(
            "P2",
            " ".join(sorted(x + y for x, y in relation)) or "empty",
            oracle,
            a,
            a and b,
        )
    # P3. Fixed representative and correct basic, three potential children.
    src = model({"n": "Net", "p": "Place"}, [("places", "n", "p")])
    for bits in product([0, 1], repeat=3):
        children = {x for x, b in zip("bch", bits) if b}
        dst = model(
            {"o": "OrState", "b": "Basic", "c": "Basic", "h": "HyperEdge"},
            [("contains", "o", x) for x in children],
            [("p", "o"), ("p", "b")],
        )
        assert valid(specs["P"].transformations[0].target_metamodel, dst)
        assert all(matches("P1", src, dst) + matches("P2", src, dst))
        a, b = matches("P3", src, dst)
        record(
            "P3", "".join(sorted(children)) or "empty", children == {"b"}, a, a and b
        )
    # P6. One intended chart plus zero or more unexplained charts.
    for extra in range(3):
        dst = model(
            {str(i): "Statechart" for i in range(extra + 1)}, traces=[("n", "0")]
        )
        accept = all(matches("P6", src, dst))
        assert accept
        table.append(["P6", f"{extra} extra", int(extra == 0), int(accept), ""])
    # G1. Two labelled edges, every directed endpoint assignment over two nodes.
    pairs = list(product("ab", repeat=2))

    def graph(edges, out):
        return model(
            {"a": "Vertex" if out else "Node", "b": "Vertex" if out else "Node"}
            | {str(i): "Arc" if out else "Edge" for i in range(len(edges))},
            [
                (r, str(i), x)
                for i, ends in enumerate(edges)
                for r, x in zip(("src", "dst"), ends)
            ],
            [(x, x) for x in ["a", "b", "0", "1"]] if out else [],
        )

    for before in product(pairs, repeat=2):
        src = graph(before, False)
        reverse = tuple((b, a) for a, b in before)
        for after in product(pairs, repeat=2):
            dst = graph(after, True)
            loop, nonloop = matches("G1", src, dst)
            record(
                "G1-fixed",
                str((before, after)),
                after == reverse,
                nonloop,
                loop and nonloop,
            )
        dst = graph(reverse + (("a", "b"),), True)
        assert all(matches("G1", src, dst))
        table.append(["G1-extra", str(before), 0, 1, ""])
    # R2. The external oracle checks the literal too. Distinct listed outputs
    # are projected to as many triple records, dropping their lexical values.
    for null, words in product([False, True], [(), ("7",), ("8",), ("7", "8")]):
        src = model({"c": "Cell"})
        src.set_attr("c", "isNull", null)
        dst = model(
            {w: "LiteralTriple" for w in words}, traces=[("c", w) for w in words]
        )
        a, b = matches("R2", src, dst)
        oracle = words == (() if null else ("7",))
        assert (a and b) == (len(words) == int(not null))
        table.append(["R2", str((null, words)), int(oracle), int(a and b), ""])
    # G4. Consequences are not a full characterization of the union.
    for before, after in [
        (["ab", "bc", "cd"], ["ab", "bc", "cd", "ac", "bd", "ad"]),
        (["ab", "ba"], ["ab", "ba"]),
    ]:

        def chain(edges, out):
            g = graph(edges, out)
            g.traces.clear()
            for v in "abcd":
                g.ensure_node(v, "Vertex" if out else "Node")
                if out:
                    g.add_trace(v, v)
            return g

        src, dst = chain(before, False), chain(after, True)
        oracle = set(before) | {a + d for a, b in before for c, d in before if b == c}
        assert set(after) != oracle and all(matches("G4", src, dst))
        table.append(["G4", str((before, after)), 0, 1, ""])
    save(
        "comparisons.csv",
        ["task", "configuration", "oracle", "candidate", "refined"],
        table,
    )
    for task in dict.fromkeys(r[0] for r in table):
        rows = [r for r in table if r[0] == task]
        print(
            task,
            len(rows),
            sum(r[3] > r[2] for r in rows),
            "extra accepts",
            sum(r[3] < r[2] for r in rows),
            "extra rejects",
        )


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--repo", help="Path to dsltrans-verification at 5e7ae3a")
    args = cli.parse_args()
    index = compile_all()
    probe()
    if args.repo:
        configure(args.repo)
        solver_runs()
        compare(
            (
                Path(args.repo)
                / "packages/prover/examples/simplepdl2tina_concrete.dslt"
            ).read_text()
        )
