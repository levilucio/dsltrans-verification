"""Compare the static absence analysis against the same prover with it disabled."""

import argparse
import csv
import random
from collections import defaultdict
from contextlib import nullcontext
from pathlib import Path
from statistics import median
from time import perf_counter_ns
from unittest.mock import patch

from requirement_cases import CAMPUS, DEPLOY, EXAMPLES
from run_requirements import mutate

from dsltrans.certificates import _valid
from dsltrans.concrete_model import ConcreteModel
from dsltrans.concrete_property_checker import check_property_concrete
from dsltrans.parser import parse_dsltrans
from dsltrans.runtime_engine import execute_transformation
from dsltrans.smt_direct import SMTDirectConfig, SMTDirectVerifier

HERE = EXAMPLES / "absence"
FAIL = {"AllPackageSchemas", "WorkTransition", "OneGrantPerPair"}


def specimen(nodes, links):
    model = ConcreteModel()
    for name, cls in nodes.items():
        model.ensure_node(name, cls)
    for link in links:
        model.add_edge(*link)
    return model


def examples():
    # One package contains an abstract class. Its extra schema has no root edge.
    db = specimen(
        {"m": "Model", "other": "Model", "p": "Package", "c": "Class"},
        [("root", "m", "p"), ("packagedElement", "p", "c")],
    )
    db.set_attr("p", "name", "Pkg1")
    db.set_attr("c", "name", "C")
    db.set_attr("c", "isAbstract", True)
    yield "class2relational", db

    # Two parallel delegations and one self-delegation.
    acl = specimen(
        {
            "org": "OrgModel",
            "a": "Role",
            "b": "Role",
            "d": "Delegation",
            "e": "Delegation",
            "loop": "Delegation",
        },
        [("nodes", "org", "a"), ("nodes", "org", "b")],
    )
    for key in ["d", "e", "loop"]:
        acl.add_edge("edges", "org", key)
        acl.add_edge("src", key, "a")
        acl.add_edge("dst", key, "a" if key == "loop" else "b")
    yield "organization2accesscontrol", acl

    net = specimen(
        {
            "m": "Model",
            "p": "Process",
            "a": "WorkDefinition",
            "b": "WorkDefinition",
            "seq": "WorkSequence",
            "loop": "WorkSequence",
        },
        [("root", "m", "p"), ("works", "p", "a"), ("works", "p", "b")],
    )
    for key in ["a", "b"]:
        net.set_attr(key, "isComposite", False)
    for key in ["seq", "loop"]:
        net.add_edge("sequences", "p", key)
        net.add_edge("predecessor", key, "a")
        net.add_edge("successor", key, "a" if key == "loop" else "b")
    yield "simplepdl2tina", net

    uni = specimen(
        {
            "u": "University",
            "d": "Department",
            "p": "Professor",
            "other": "Professor",
            "c": "Course",
            "s": "Student",
        },
        [
            ("depts", "u", "d"),
            ("courses", "d", "c"),
            ("teaches", "p", "c"),
            ("enrolled", "s", "c"),
        ],
    )
    for key in ["s", "p", "other"]:
        uni.add_edge("members", "d", key)
    yield "university2itsystem", uni


def contracts():
    for name, source in examples():
        base = (EXAMPLES / (name + "_concrete.dslt")).read_text()
        spec = parse_dsltrans(base + "\n" + (HERE / (name + ".dslt")).read_text())
        t = spec.transformations[0]
        if not _valid(t.source_metamodel, source):
            raise AssertionError(name)
        target, _ = execute_transformation(t, source)
        for p in spec.properties[len(parse_dsltrans(base).properties) :]:
            expected = "VIOLATED" if p.name in FAIL else "HOLDS"
            ctrl = check_property_concrete(t, source, target, target.traces, p)
            if not ctrl.checked_pre_matches or ctrl.status.upper() != expected:
                raise AssertionError((name, p.name, ctrl))
            yield name, spec, p, expected, ctrl.checked_pre_matches


def tasks():
    yield from contracts()
    for name, labels in [
        (DEPLOY, ["NoSelfLoop"]),
        (CAMPUS, ["OnlyEnrolled", "LocalExclusion", "LocalGrant"]),
    ]:
        spec = parse_dsltrans((EXAMPLES / "counting" / (name + ".dslt")).read_text())
        for label in labels:
            p = next(x for x in spec.properties if x.name == label)
            yield name, spec, p, "HOLDS", None
            if label == "OnlyEnrolled":
                yield (
                    "ignore enrollment",
                    mutate(spec, "ignore enrollment"),
                    p,
                    "VIOLATED",
                    None,
                )


def check(spec, p, enabled, timeout_ms=10000):
    config = SMTDirectConfig(timeout_ms=timeout_ms)
    context = (
        nullcontext()
        if enabled
        else patch("dsltrans.absence.analyze", new=lambda t, p: (None, ()))
    )
    with context:
        start = perf_counter_ns()
        result = SMTDirectVerifier(spec, config).verify_property(p)
        return result, (perf_counter_ns() - start) / 1e6


def measure(rounds, destination):
    runs = [(case, enabled) for case in tasks() for enabled in (False, True)]
    times = defaultdict(list)
    rng = random.Random(20261213)
    for n in range(rounds + 1):
        rng.shuffle(runs)
        for (domain, spec, p, want, matches), enabled in runs:
            result, duration = check(spec, p, enabled)
            if (
                result.result.name != want
                or not result.is_complete
                or (want == "VIOLATED" and not result.counterexample)
            ):
                raise AssertionError(
                    (domain, p.name, n, enabled, result.result, result.message)
                )
            if n:
                key = (
                    domain,
                    p.name,
                    "on" if enabled else "off",
                    want,
                    matches,
                    result.message,
                )
                times[key].append(duration)
    if len(times) != len(runs) or any(len(xs) != rounds for xs in times.values()):
        raise AssertionError("Inconsistent evidence between timed runs")
    with Path(destination).open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(
            [
                "transformation",
                "property",
                "analysis",
                "result",
                "fixture_matches",
                "evidence",
                "median_ms",
                *[f"run{i + 1}_ms" for i in range(rounds)],
            ]
        )
        for key, xs in sorted(times.items()):
            writer.writerow([*key, round(median(xs), 5), *[round(x, 5) for x in xs]])
    print(len(runs), "configurations,", rounds, "timed rounds")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--rounds", type=int, default=11)
    cli.add_argument("--out", default="absence-results.csv")
    args = cli.parse_args()
    if args.rounds < 1:
        cli.error("--rounds must be positive")
    measure(args.rounds, args.out)
