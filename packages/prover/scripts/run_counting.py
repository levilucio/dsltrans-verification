"""Generate counted requirements and measure matched contract variants."""

import argparse
import csv
import platform
import random
from collections import defaultdict
from dataclasses import replace
from pathlib import Path
from statistics import median
from time import perf_counter_ns

import z3

from contextlib import nullcontext
from unittest.mock import patch
from dsltrans.cutoff import check_fragment
from dsltrans.parser import parse_dsltrans
from dsltrans.smt_direct import SMTDirectConfig, SMTDirectVerifier
from requirement_cases import CAMPUS, DEPLOY, EXAMPLES, cases, specification
from run_requirements import MUTATIONS, concrete, mutate

OUT = EXAMPLES / "counting"

EXTRA = {
    DEPLOY: """
property NoDuplicate "A dependency shall never produce more than one connector." {
    precondition { any dep : Dependency }
    postcondition atmost 1 wire {
        wire : Connector
        wire <--trace-- dep
    }
}

property NoSelfLoop "A dependency with identical ends shall not produce a connector." {
    precondition {
        any dep : Dependency
        any n : ComponentNode
        direct a : src -- dep.n
        direct b : dst -- dep.n
    }
    postcondition absent {
        wire : Connector
        wire <--trace-- dep
    }
}
""",
    CAMPUS: """
property OnlyEnrolled "A student without an enrollment shall have no recorded access to this course." {
    precondition {
        any s : Student
        any c : Course
    }
    without { direct excluded : enrolled -- s.c }
    postcondition absent {
        account : StudentAccount
        resource : Resource
        grant : AccessRecord
        log : accessLogs -- resource.grant
        to : grantedTo -- grant.account
        account <--trace-- s
        resource <--trace-- c
    }
}

property OneAccount "Every student shall receive exactly one student account." {
    precondition { any s : Student }
    postcondition exactly 1 account {
        account : StudentAccount
        account <--trace-- s
    }
}
""",
}


def access_contract(enrolled):
    clause = "direct enrollment : enrolled -- s.c"
    name, condition, quantifier = (
        (
            "LocalGrant",
            "An enrolled student shall have a recorded grant for a course in their department.",
            "atleast 1 grant",
        )
        if enrolled
        else (
            "LocalExclusion",
            "A student shall never have a recorded grant for a course in their department unless enrolled.",
            "absent",
        )
    )
    return f"""
property {name} "{condition}" {{
    precondition {{
        any u : University
        any d : Department
        any s : Student
        any c : Course
        direct group : depts -- u.d
        direct member : members -- d.s
        direct course : courses -- d.c
        {clause if enrolled else ""}
    }}
    {"" if enrolled else "without { " + clause + " }"}
    postcondition {quantifier} {{
        account : StudentAccount
        resource : Resource
        grant : AccessRecord
        log : accessLogs -- resource.grant
        to : grantedTo -- grant.account
        account <--trace-- s
        resource <--trace-- c
    }}
}}
""".replace("        \n", "").replace("    \n", "")


def counted(domain):
    header = specification(domain).split("property ", 1)[0].rsplit("//", 1)[0].rstrip()
    parts = [header]
    for case in cases():
        if case.domain != domain:
            continue
        root = list(case.target)[-1]
        origins = [y for x, y in case.traces if x == root]
        role = {
            "Connector": f"connector for dependency {origins[0]}",
            "Resource": f"resource for course {origins[0]}",
            "AccessRecord": f"access record for {origins[0]} on course {origins[-1]}",
        }[case.target[root]]
        text = case.render().replace(
            "postcondition {", f"postcondition exactly 1 {root} {{"
        )
        text = text.replace(
            "property " + case.name + " {",
            f'property {case.name}Unique "{case.requirement} Exactly one {role} shall participate in this configuration." {{',
        )
        parts.append(text)
    if domain == CAMPUS:
        parts.extend(access_contract(flag).strip() for flag in [True, False])
    return "\n\n".join(parts) + "\n" + EXTRA[domain]


def threshold(k, copies):
    # Independent sites model replicas. A single unbounded pair producer
    # instead needs k+1 distinct B objects to refute the cap.
    rules = (
        " ".join(
            f"rule R{i} {{ match {{ any a : A }} apply {{ x : X }} }}"
            for i in range(copies)
        )
        if copies
        else "rule FromPair { match { any a : A any b : B } apply { x : X } }"
    )
    return parse_dsltrans(f"""
metamodel S {{ class A {{}} class B {{}} }}
metamodel T {{ class X {{}} }}
transformation Transform : S -> T {{ layer L {{ {rules} }} }}
property Threshold {{ precondition {{ any a : A }}
  postcondition {"exactly" if copies else "atmost"} {k} x {{ x : X x <--trace-- a }}
}}
""")


def jobs():
    examples = {c.name: c for c in cases()}
    for domain in (DEPLOY, CAMPUS):
        spec = parse_dsltrans(counted(domain))
        for p in spec.properties:
            if p.name.endswith("Unique"):
                case = examples[p.name.removesuffix("Unique")]
                wanted = "VIOLATED" if case.name[:3] in ("D10", "U09") else "HOLDS"
                if concrete(spec, case, p)[0].status.upper() != wanted:
                    raise AssertionError(p.name)
                original = replace(p, cardinality=None, id=case.name, name=case.name)
                if check_fragment(spec.transformations[0], original)[0]:
                    yield case.name, "legacy", spec, original, wanted
                yield case.name, "without_key", spec, p, wanted
                for mode in ("atleast", "atmost", "exactly"):
                    variant = replace(p, cardinality=replace(p.cardinality, mode=mode))
                    yield (
                        case.name,
                        mode,
                        spec,
                        variant,
                        "HOLDS" if mode == "atmost" else wanted,
                    )
            else:
                yield p.name, p.cardinality.mode, spec, p, "HOLDS"
        for change, probe in MUTATIONS[domain]:
            name = "OnlyEnrolled" if change == "ignore enrollment" else probe
            p = next(p for p in spec.properties if p.name.startswith(name))
            yield p.name, "mutant:" + change, mutate(spec, change), p, "VIOLATED"
            if change == "duplicate connectors":
                large = next(p for p in spec.properties if p.name.startswith("D12"))
                yield (
                    large.name,
                    "mutant:" + change,
                    mutate(spec, change),
                    large,
                    "VIOLATED",
                )
                p = next(p for p in spec.properties if p.name == "NoDuplicate")
                yield p.name, "mutant:" + change, mutate(spec, change), p, "VIOLATED"
    for k in (1, 2, 4, 8, 16, 32):
        for copies in (k, 0):
            spec = threshold(k, copies)
            yield (
                f"{'replicas' if copies else 'pairs'}_{k}",
                ("exactly" if copies else "atmost"),
                spec,
                spec.properties[0],
                "HOLDS" if copies else "VIOLATED",
            )


def measure(repeats, destination):
    tasks = list(jobs())
    stats = defaultdict(list)
    rng = random.Random(20261213)
    for rep in range(repeats + 1):
        rng.shuffle(tasks)
        for label, mode, spec, prop, expected in tasks:
            # Fresh verifier each time. Parsing, fixture construction and
            # independent concrete controls are outside the timed interval.
            config = SMTDirectConfig(
                bound=1024,
                use_cutoff=True,
                use_per_class_type_bounds=True,
                per_class_bound_mode="strict_theorem",
                dependency_mode="trace_attr_aware",
                timeout_ms=10000,
            )
            with (
                patch("dsltrans.counting.site_bound", new=lambda t, p: None)
                if mode == "without_key"
                else nullcontext()
            ):
                start = perf_counter_ns()
                r = SMTDirectVerifier(spec, config).verify_property(prop)
                elapsed = (perf_counter_ns() - start) / 1e6
            if r.result.name != expected or not r.is_complete:
                raise AssertionError((label, mode, r.result, r.message))
            if rep:
                q = prop.postcondition
                stats[
                    label,
                    mode,
                    (prop.cardinality and prop.cardinality.root) or "-",
                    len(prop.precondition.elements),
                    len(q.elements),
                    len(q.links),
                    r.cutoff_K,
                    expected,
                    len((r.counterexample or {}).get("nodes", {})),
                    r.message,
                ].append(elapsed)
    if len(stats) != len(tasks) or any(
        len(times) != repeats for times in stats.values()
    ):
        raise AssertionError("Inconsistent evidence between timed runs")
    with Path(destination).open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(
            [
                "case",
                "mode",
                "root",
                "pre",
                "post",
                "post_links",
                "cutoff",
                "result",
                "replay_nodes",
                "evidence",
                "median_ms",
                *[f"run{i + 1}_ms" for i in range(repeats)],
            ]
        )
        for key, times in sorted(stats.items()):
            writer.writerow(
                [*key, round(median(times), 4), *[round(x, 4) for x in times]]
            )
    print(
        platform.python_version(),
        z3.get_version_string(),
        len(tasks),
        "cases",
        repeats,
        "rounds",
    )


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument(
        "--write", action="store_true", help="Update the two specification fixtures"
    )
    cli.add_argument("--rounds", type=int, default=9)
    cli.add_argument("--out", default="counting-results.csv")
    args = cli.parse_args()
    for domain in (DEPLOY, CAMPUS):
        path = OUT / (domain + ".dslt")
        if args.write:
            path.write_text(counted(domain))
        elif path.read_text() != counted(domain):
            raise ValueError(f"{path} differs from its generator")
    if args.rounds:
        measure(args.rounds, args.out)
