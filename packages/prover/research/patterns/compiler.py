"""CDSE 0.2. Expand semantic phrases before submitting atomic DSLTrans contracts."""

from dataclasses import dataclass
from pathlib import Path
import csv
import json
import re

from pilot import cde
from dsltrans.parser import parse_dsltrans
from dsltrans.counting import validate_contract
from dsltrans.smt_direct import SMTDirectConfig, SMTDirectVerifier

HERE = Path(__file__).resolve().parent
EXAMPLES = HERE.parents[1] / "examples"
cde.LEX["pn2sc_init"] = json.loads((HERE / "pn.json").read_text())
OWN = re.compile(
    r"Each (.+?) shall have its own (.+?)(?: containing only its corresponding (.+))?\."
)


def expand(domain, sentence):
    """Emit a conjunction. Only the dictionary may designate the whole child domain."""
    sentence = " ".join(sentence.split())
    m = OWN.fullmatch(sentence)
    if not m:
        return cde.compile_sentence(domain, sentence)
    src, owner, child = m.groups()
    d = cde.LEX[domain]
    if src not in d["source"] or owner not in d["target"]:
        raise ValueError("Unregistered source or representative")
    result = d["result"]
    clauses = [
        f"Each {src} shall correspond to exactly one {owner}.",
        f"For each {src} A and another {src} B, the {result} shall contain no {owner} O for A such that O also represents B.",
    ]
    if child:
        scope = d.get("contents", {}).get(owner)
        if not scope or child not in scope["children"]:
            raise ValueError("No reviewed containment scope")
        clauses += [
            f"Each {src} shall correspond to exactly one {child}.",
            f"For each {src} P, the {result} shall contain exactly one {child} B for P such that an {owner} O for P contains B.",
            f"For each {src} P, the {result} shall contain exactly one {scope['supertype']} S such that an {owner} O for P contains S.",
        ]
    return [g for s in clauses for g in cde.compile_sentence(domain, s)]


@dataclass(frozen=True)
class Plan:
    domain: str
    spec: object
    groups: dict
    blocks: str


def requirements():
    with (HERE / "requirements.tsv").open() as f:
        return list(csv.DictReader(f, delimiter="\t"))


def compile_plan(domain, rows=None, base=None):
    if base is None:
        base = (EXAMPLES / (domain + "_concrete.dslt")).read_text()
    groups, blocks, names = {}, [], {}
    for row in requirements() if rows is None else rows:
        if row["domain"] != domain:
            continue
        key = row["id"]
        if key in groups or not re.fullmatch("[A-Z][A-Za-z0-9]*", key):
            raise ValueError("Duplicate or malformed requirement ID")
        groups[key] = []
        for g in expand(domain, row["sentence"]):
            signature = json.dumps(g, sort_keys=True)
            if signature not in names:
                name = f"CDSE{len(names) + 1}"
                names[signature] = name
                blocks.append(cde.render(name, g))
            groups[key].append(names[signature])
    if not groups:
        raise ValueError("No requirements")
    text = "\n".join(blocks)
    spec = parse_dsltrans(base + "\n" + text)
    if len(spec.transformations) != 1:
        raise ValueError("Expected a single transformation")
    if any(p.name in names.values() for p in spec.properties[: -len(names)]):
        raise ValueError("Property name collision")
    for p in spec.properties[-len(names) :]:
        validate_contract(spec.transformations[0], p)
    return Plan(domain, spec, groups, text)


def conjunction(results):
    if not results:
        raise ValueError("Empty requirement")
    if any(r.result.name == "VIOLATED" and r.counterexample for r in results):
        return "VIOLATED"
    if all(r.is_complete and r.result.name == "HOLDS" for r in results):
        return "HOLDS"
    return "UNKNOWN"


def verify(plan, keys=None, share=True, first=False, timeout=10000):
    """Sharing is scoped to the current specification, prover config and run."""
    verifier = SMTDirectVerifier(plan.spec, SMTDirectConfig(timeout_ms=timeout))
    props = {p.name: p for p in plan.spec.properties}
    cache, checks, verdicts = {}, [], []
    for key in plan.groups if keys is None else keys:
        results = []
        for name in plan.groups[key][:1] if first else plan.groups[key]:
            if not share or name not in cache:
                result = verifier.verify_property(props[name])
                checks.append((key, name, result))
                # Do not entrench a timeout, retry inconclusive obligations.
                if (
                    share
                    and (result.is_complete or result.counterexample)
                    and result.result.name != "UNKNOWN"
                ):
                    cache[name] = result
            else:
                result = cache[name]
            results.append(result)
        verdicts.append((key, conjunction(results)))
    return verdicts, checks
