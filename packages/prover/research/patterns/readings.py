"""Find distinguishing executions for plausible, manually supplied readings."""

import json
from dataclasses import replace

from patterns.compiler import compile_plan, verify
from patterns.experiment import DOMAINS, OUT, mutants

# Here the text is deliberately less precise than the formal clauses.
# P3:4 denotes the first four atoms of P3, leaving out the unrestricted child count.
PAIRS = [
    (
        "Initialize each place with its basic state inside its own OR state.",
        "additional child",
        "P3:4",
        "P3",
        "May the initial OR state contain any other state?",
    ),
    (
        "Translate the input arcs into connections between the corresponding states.",
        "spurious incoming arc",
        "P5",
        "P5 P7",
        "May an extra connection appear between two representatives?",
    ),
    (
        "Record one grant per enrolled student on courses in their department.",
        "ignore enrollment",
        "U2:1",
        "U2",
        "Must unmatched student and course pairs have zero such grants?",
    ),
    (
        "Keep the connections along the route through the relay.",
        "split relay",
        "D2",
        "D2 D3",
        "Must the two connectors meet at the very same deployed node?",
    ),
]


def interpret(plan, reading):
    atoms = []
    for part in reading.split():
        name, _, limit = part.partition(":")
        atoms.extend(plan.groups[name][: int(limit) if limit else None])
    v, checks = verify(replace(plan, groups={"reading": atoms}))
    return dict(
        contracts=atoms,
        result=v[0][1],
        witness=next(
            (r.counterexample for _, _, r in checks if r.counterexample), None
        ),
    )


def investigate():
    plans = {d: compile_plan(d) for d in DOMAINS}
    changes = {op: pl for op, k, pl in mutants(plans)}
    for text, op, weak, strong, question in PAIRS:
        mutant = changes[op]
        original = plans[mutant.domain]
        left = interpret(mutant, weak)
        right = interpret(mutant, strong)
        assert set(left["contracts"]) < set(right["contracts"])
        assert interpret(original, strong)["result"] == "HOLDS"
        assert (
            left["result"] == "HOLDS"
            and right["result"] == "VIOLATED"
            and right["witness"]
        ), (op, left, right)
        yield dict(
            text=text,
            question=question,
            domain=mutant.domain,
            change=op,
            original="both hold",
            weaker=left,
            stronger=right,
        )


if __name__ == "__main__":
    data = list(investigate())
    (OUT / "readings.json").write_text(
        json.dumps(data, indent=2, sort_keys=True) + "\n"
    )
