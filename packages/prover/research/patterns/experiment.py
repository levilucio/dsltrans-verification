"""Benchmark matched requirements, retaining inconclusive answers and raw samples."""

import argparse
import csv
import json
import platform
import random
from collections import defaultdict
from contextlib import contextmanager
from dataclasses import replace
from functools import partial
from math import ceil
from statistics import median
from time import perf_counter_ns
from unittest.mock import patch

import z3
from patterns.compiler import EXAMPLES, HERE, compile_plan, requirements, verify
from run_requirements import mutate

from dsltrans import absence, counting

OUT = HERE / "results"
DOMAINS = dict.fromkeys(r["domain"] for r in requirements())


@contextmanager
def baseline(enabled):
    with (
        patch.object(absence, "analyze", partial(absence.analyze, semantic=enabled)),
        patch.object(
            counting,
            "single_child",
            counting.single_child if enabled else lambda *_: False,
        ),
    ):
        yield


def mutants(plans):
    for k, key, op in [
        ("component2deployment", "D3", "reverse endpoints"),
        ("component2deployment", "D3", "split relay"),
        ("university2itsystem", "U2", "ignore enrollment"),
        ("university2itsystem", "U2", "omit student access"),
    ]:
        pl = plans[k]
        yield op, key, replace(pl, spec=mutate(pl.spec, op))
    for k, key, op, source, target in [
        (
            "simplepdl2tina",
            "S2",
            "shared resource place",
            "match { any r : Resource }",
            "match { any r : Resource any anotherResource : Resource }",
        ),
        (
            "pn2sc_init",
            "P3",
            "additional child",
            "member : contains -- o.b",
            "member : contains -- o.b extra : HyperEdge added : contains -- o.extra",
        ),
        ("pn2sc_init", "P3", "missing membership", "member : contains -- o.b", ""),
        (
            "pn2sc_init",
            "P5",
            "reverse incoming arc",
            "n : next -- o.h",
            "n : next -- h.o",
        ),
        ("pn2sc_init", "P7", "spurious incoming arc", "direct a : inputArc -- p.t", ""),
    ]:
        src = (EXAMPLES / (k + "_concrete.dslt")).read_text()
        assert src.count(source) == 1
        yield op, key, compile_plan(k, base=src.replace(source, target))


def write(name, header, rows):
    with (OUT / name).open("w", newline="") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(header)
        writer.writerows(rows)


def benchmark(n):
    OUT.mkdir(exist_ok=True)
    plans = {d: compile_plan(d) for d in DOMAINS}
    for d, plan in plans.items():
        (OUT / (d + ".dslt")).write_text(plan.blocks)
    (OUT / "groups.json").write_text(
        json.dumps({d: p.groups for d, p in plans.items()}, indent=2) + "\n"
    )
    jobs = []
    for d, p in plans.items():
        for key in p.groups:
            jobs.append((key, p, [key], "HOLDS"))
        jobs.append((d, p, list(p.groups), "HOLDS"))
    for op, k, p in mutants(plans):
        jobs.append((op, p, [k], "VIOLATED"))
    pn = plans["pn2sc_init"]
    for copies in [2, 5, 10]:
        jobs.append(
            (f"repeated-{copies}", pn, ["P1", "P2", "P3", "P4"] * copies, "HOLDS")
        )
    modes = {
        "core": (False, False, True),
        "before": (False, False, False),
        "static": (True, False, False),
        "shared": (True, True, False),
    }
    rng = random.Random(236)
    rows = []
    proofs = []
    samples = defaultdict(list)
    evidence = {}
    for i in range(-1, n):
        order = [
            (job, m)
            for job in jobs
            for m in modes
            if (m != "core" or len(job[2]) == 1 and job[3] == "HOLDS")
            and (m != "shared" or len(job[2]) > 1)
            and (not job[0].startswith("repeated-") or m != "before")
        ]
        rng.shuffle(order)
        for (label, plan, keys, want), mode in order:
            static, share, first = modes[mode]
            if first:
                plan = replace(plan, groups={k: plan.groups[k][:1] for k in keys})
            with baseline(static):
                start = perf_counter_ns()
                verdicts, checks = verify(plan, keys, share)
                elapsed = (perf_counter_ns() - start) / 1e6
            states = set(v for k, v in verdicts)
            if states != {want}:
                raise RuntimeError(
                    (label, mode, verdicts, [(n, r.message) for k, n, r in checks])
                )
            if i < 0:
                for k, prop, r in checks:
                    proofs.append([label, mode, k, prop, r.result.name, r.message])
                    if r.counterexample:
                        evidence.setdefault(label, {}).setdefault(mode, {})[prop] = (
                            r.counterexample
                        )
                continue
            row = [label, mode, len(keys), len(checks), want]
            samples[tuple(row)].append(elapsed)
            rows.append([*row, i, f"{elapsed:.4f}"])
    cols = ["case", "mode", "requirements", "calls", "verdict"]
    write("timings.csv", cols + ["round", "ms"], rows)
    write(
        "summary.csv",
        cols + ["median_ms", "p95_ms"],
        [
            [*k, f"{median(xs):.3f}", f"{sorted(xs)[ceil(0.95 * n) - 1]:.3f}"]
            for k, xs in sorted(samples.items())
        ],
    )
    write(
        "proofs.csv",
        ["case", "mode", "requirement", "contract", "verdict", "reason"],
        proofs,
    )
    (OUT / "witnesses.json").write_text(
        json.dumps(evidence, indent=2, sort_keys=True) + "\n"
    )
    (OUT / "environment.json").write_text(
        json.dumps(
            dict(
                python=platform.python_version(),
                z3=z3.get_version_string(),
                os=platform.system(),
                machine=platform.machine(),
                rounds=n,
                warmup=1,
                seed=236,
            ),
            indent=2,
        )
        + "\n"
    )


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--rounds", type=int, default=21)
    args = cli.parse_args()
    if args.rounds < 1:
        cli.error("Use at least one round")
    benchmark(args.rounds)
