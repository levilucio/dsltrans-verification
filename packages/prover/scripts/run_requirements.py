"""Reproduce the natural-language contract and mutation matrices."""

import argparse
import csv
from dataclasses import replace
from io import StringIO
from time import perf_counter

from dsltrans.concrete_property_checker import check_property_concrete
from dsltrans.cutoff import check_fragment
from dsltrans.parser import parse_dsltrans
from dsltrans.runtime_engine import execute_transformation
from dsltrans.smt_direct import SMTDirectConfig, SMTDirectVerifier
from requirement_cases import CAMPUS, DEPLOY, EXAMPLES, cases, specification

# Each seeded change has one symbolic probe in addition to the concrete suite.
MUTATIONS = {
    DEPLOY: [
        ("reverse endpoints", "D01"),
        ("split relay", "D01"),
        ("omit connector containment", "D01"),
        ("duplicate connectors", "D01"),
    ],
    CAMPUS: [
        ("omit ownership", "U04"),
        ("omit instructor access", "U04"),
        ("omit student access", "U04"),
        ("ignore enrollment", "U10"),
    ],
}


def mutate(spec, change):
    t = spec.transformations[0]
    drop = {
        "omit ownership": "Teaches2Owner",
        "omit instructor access": "Teaches2Access",
        "omit student access": "Enrolled2Access",
    }
    layers = []
    for layer in t.layers:
        rules = []
        for rule in layer.rules:
            if rule.name == drop.get(change):
                continue
            if rule.name == "Edge2Edge":
                links = rule.apply_links
                if change == "reverse endpoints":
                    ends = {str(l.assoc_type): l.target for l in links}
                    reverse = {"src": ends["dst"], "dst": ends["src"]}
                    rule = replace(
                        rule,
                        apply_links=tuple(
                            replace(l, target=reverse.get(str(l.assoc_type), l.target))
                            for l in links
                        ),
                    )
                elif change == "omit connector containment":
                    rule = replace(
                        rule,
                        apply_links=tuple(
                            l for l in links if str(l.assoc_type) != "edges"
                        ),
                    )
                elif change == "split relay":
                    # A fresh destination for each hop still traces to its
                    # source endpoint, but cannot be the next hop's origin.
                    dst = next(l.target for l in links if str(l.assoc_type) == "dst")
                    container = next(l for l in links if str(l.assoc_type) == "edges")
                    node_link = replace(
                        container,
                        id="copy",
                        name="copy",
                        assoc_type="nodes",
                        target=dst,
                    )
                    rule = replace(
                        rule,
                        apply_links=links + (node_link,),
                        backward_links=tuple(
                            b for b in rule.backward_links if b.apply_element != dst
                        ),
                    )
                elif change == "duplicate connectors":
                    rules.append(
                        replace(rule, name="ExtraConnector", id="ExtraConnector")
                    )
            if rule.name == "Enrolled2Access" and change == "ignore enrollment":
                rule = replace(
                    rule,
                    match_links=tuple(
                        l for l in rule.match_links if str(l.assoc_type) != "enrolled"
                    ),
                )
            rules.append(rule)
        if rules:
            layers.append(replace(layer, rules=tuple(rules)))
    if tuple(layers) == t.layers:
        raise ValueError(f"No rule changed for {change}")
    return replace(spec, transformations=(replace(t, layers=tuple(layers)),))


def concrete(spec, case, prop):
    t = spec.transformations[0]
    source = case.witness()
    target, _ = execute_transformation(t, source)
    result = check_property_concrete(t, source, target, target.traces, prop)
    if not result.checked_pre_matches or result.status not in ("holds", "violated"):
        raise ValueError(f"{case.name}: {result}")
    return result, target


def stronger_check(case, target):
    """Independent checks of two extra clauses on specific concrete scenarios."""
    if case.name == "D01Relay":
        return all(
            len(target.get_traced_targets(dep, "Connector")) == 1
            for dep, cls in case.source.items()
            if cls == "Dependency"
        )
    if case.name == "U10Separate":
        students = {
            acct: person
            for person, cls in case.source.items()
            if cls == "Student"
            for acct in target.get_traced_targets(person, "StudentAccount")
        }
        courses = {
            resource: course
            for course, cls in case.source.items()
            if cls == "Course"
            for resource in target.get_traced_targets(course, "Resource")
        }
        for log in target.edges:
            if log.assoc_name != "accessLogs":
                continue
            for grant in target.edges:
                if (
                    grant.assoc_name == "grantedTo"
                    and grant.source_id == log.target_id
                    and grant.target_id in students
                    and ("enrolled", students[grant.target_id], courses[log.source_id])
                    not in case.inputs
                ):
                    return False
    return True


def symbolic(spec, prop, expected):
    in_fragment, _ = check_fragment(spec.transformations[0], prop)
    config = SMTDirectConfig(
        bound=1024,
        use_cutoff=in_fragment,
        use_per_class_type_bounds=True,
        per_class_bound_mode="strict_theorem",
        dependency_mode="trace_attr_aware",
        timeout_ms=10000,
    )
    result = SMTDirectVerifier(spec, config).verify_property(prop)
    if result.result.name.lower() != expected:
        raise ValueError(
            f"{prop.name}: concrete {expected}, symbolic {result.result.name} ({result.message})"
        )
    return result


def table(rows):
    out = StringIO()
    writer = csv.DictWriter(out, fieldnames=rows[0], lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    return out.getvalue()


def benchmark():
    files, coverage, mutations = {}, [], []
    for domain in (DEPLOY, CAMPUS):
        files[domain + ".dslt"] = text = specification(domain)
        spec = parse_dsltrans(text)
        passing = {}
        selected = (case for case in cases() if case.domain == domain)
        for case, prop in zip(selected, spec.properties, strict=True):
            if prop.name != case.name:
                raise ValueError(case.name)
            result, target = concrete(spec, case, prop)
            if not stronger_check(case, target):
                raise ValueError(f"Unexpected baseline output for {case.name}")
            proof = symbolic(spec, prop, result.status)
            if result.status == "holds":
                passing[case.name[:3]] = case, prop
            coverage.append(
                dict(
                    property=case.name,
                    requirement=case.requirement,
                    pre_nodes=len(case.source),
                    pre_links=len(case.inputs),
                    post_nodes=len(case.target),
                    post_links=len(case.outputs),
                    traces=len(case.traces),
                    concrete_matches=result.checked_pre_matches,
                    concrete=result.status,
                    symbolic=proof.result.name,
                    complete=proof.is_complete,
                    cutoff=proof.cutoff_K,
                    bound_used=proof.bound_used,
                )
            )
        for change, probe in MUTATIONS[domain]:
            mutant = mutate(spec, change)
            detected = []
            for key, (case, prop) in passing.items():
                result, target = concrete(mutant, case, prop)
                if result.status == "violated":
                    detected.append(key)
                if key == probe:
                    proof = symbolic(mutant, prop, result.status)
                    extra = stronger_check(case, target)
            if probe not in passing:
                raise ValueError(f"Missing positive control {probe}")
            mutations.append(
                dict(
                    change=change,
                    checked=len(passing),
                    detected_by=" ".join(detected),
                    probe=probe,
                    symbolic=proof.result.name,
                    complete=proof.is_complete,
                    extra_clause=("pass" if extra else "fail")
                    if change in ("duplicate connectors", "ignore enrollment")
                    else "",
                )
            )
    files["coverage.csv"] = table(coverage)
    files["mutations.csv"] = table(mutations)
    return files


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--write",
        action="store_true",
        help="Regenerate fixtures after reviewing changes",
    )
    args = parser.parse_args()
    start = perf_counter()
    for name, text in benchmark().items():
        path = EXAMPLES / "requirements" / name
        if args.write:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding="utf-8")
        elif path.read_text(encoding="utf-8") != text:
            raise SystemExit(f"Unexpected difference in {path}")
        print(name)
    print(f"Finished in {perf_counter() - start:.2f} s")


if __name__ == "__main__":
    main()
