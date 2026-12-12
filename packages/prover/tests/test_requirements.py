"""Regression tests for multi-rule witnesses, mutations and source symmetry."""

import csv
from dataclasses import replace
from io import StringIO
from pathlib import Path

import pytest

from dsltrans.concrete_property_checker import check_property_concrete
from dsltrans.model import BinOp, IntLit, VarRef
from dsltrans.parser import parse_dsltrans, parse_dsltrans_file
from dsltrans.smt_direct import SMTDirectConfig, SMTDirectVerifier


@pytest.fixture
def runner(monkeypatch):
    monkeypatch.syspath_prepend(str(Path(__file__).resolve().parents[1] / "scripts"))
    import run_requirements

    return run_requirements


def test_reproduce_requirements(runner):
    files = runner.benchmark()
    for name, text in files.items():
        assert (runner.EXAMPLES / "requirements" / name).read_text(
            encoding="utf-8"
        ) == text
    coverage = list(csv.DictReader(StringIO(files["coverage.csv"])))
    assert len(coverage) == 24
    assert {row["property"] for row in coverage if row["symbolic"] == "VIOLATED"} == {
        "D10Loopback",
        "U09Visiting",
    }
    assert sum(row["complete"] == "True" for row in coverage) == 6
    mutations = list(csv.DictReader(StringIO(files["mutations.csv"])))
    assert len(mutations) == 8
    assert {row["change"] for row in mutations if not row["detected_by"]} == {
        "duplicate connectors",
        "ignore enrollment",
    }
    assert all(
        row["extra_clause"] == "fail" for row in mutations if not row["detected_by"]
    )


def test_original_root_checks_miss_reverse_wiring(runner):
    original = parse_dsltrans_file(
        str(runner.EXAMPLES / "component2deployment_concrete.dslt")
    )
    mutant = runner.mutate(original, "reverse endpoints")
    relay = next(c for c in runner.cases() if c.name == "D01Relay")
    positive = [p for p in original.properties if "ShouldFail" not in p.name]
    assert len(positive) == 10
    assert all(runner.concrete(mutant, relay, p)[0].status == "holds" for p in positive)


def test_single_hop_misses_split_relay(runner):
    spec = parse_dsltrans(runner.specification(runner.DEPLOY))
    mutant = runner.mutate(spec, "split relay")
    relay = next(c for c in runner.cases() if c.name == "D01Relay")
    hop, chain = mutant.properties[:2]
    # Check both properties on exactly the same transformed graph.
    t = mutant.transformations[0]
    source = relay.witness()
    out, _ = runner.execute_transformation(t, source)
    result = check_property_concrete(t, source, out, out.traces, hop)
    assert result.checked_pre_matches == 2 and result.status == "holds"
    assert (
        check_property_concrete(t, source, out, out.traces, chain).status == "violated"
    )
    assert runner.symbolic(mutant, hop, "holds").is_complete


@pytest.mark.parametrize("reverse", [False, True])
@pytest.mark.parametrize("incremental", [False, True])
def test_precondition_permutations(runner, reverse, incremental):
    spec = parse_dsltrans(runner.specification(runner.DEPLOY))
    if reverse:
        spec = runner.mutate(spec, "reverse endpoints")
    prop = spec.properties[1]
    config = SMTDirectConfig(
        use_cutoff=False,
        bound=1024,
        use_per_class_type_bounds=True,
        per_class_bound_mode="strict_theorem",
        use_incremental_property_check=incremental,
    )
    for enabled in (False, True):
        result = SMTDirectVerifier(
            spec, replace(config, canonical_pre_bindings=enabled)
        ).verify_property(prop)
        assert result.result.name == ("VIOLATED" if reverse else "HOLDS")
        assert result.stats.pre_bindings == (1 if enabled else 12)


def test_precondition_observes_nonzero_source_index(runner):
    spec = runner.mutate(
        parse_dsltrans(runner.specification(runner.DEPLOY)), "reverse endpoints"
    )
    prop = spec.properties[0]
    pre = replace(prop.precondition, constraint=BinOp("==", VarRef("a"), IntLit(1)))
    prop = replace(prop, precondition=pre)
    config = SMTDirectConfig(
        use_cutoff=False,
        bound=1024,
        use_per_class_type_bounds=True,
        per_class_bound_mode="strict_theorem",
    )
    result = SMTDirectVerifier(spec, config).verify_property(prop)
    assert result.stats.pre_bindings == 2
    assert result.result.name == "VIOLATED"


@pytest.mark.parametrize(
    "domain, name",
    [
        ("class2relational", "Diag_DataTypeExistsSchemaExists_ShouldFail"),
        ("university2itsystem", "ProfCourseElementsExist"),
    ],
)
def test_joint_witness_against_unpruned_rules(runner, domain, name):
    from dsltrans.concrete_model import ConcreteModel
    from dsltrans.inheritance_flattening import (
        flatten_spec_for_property,
        flatten_transformation,
    )

    spec = parse_dsltrans_file(str(runner.EXAMPLES / f"{domain}_concrete.dslt"))
    prop = next(p for p in spec.properties if p.name == name)
    t = spec.transformations[0]
    source = ConcreteModel()
    for element in prop.precondition.elements:
        source.ensure_node(element.id, element.class_type)
    for link in prop.precondition.links:
        source.add_edge(link.assoc_type, link.source, link.target)
    if domain == "class2relational":
        source.set_attr("cls", "isAbstract", False)
        for key, value in (("cls", "C"), ("dt", "D"), ("pkg", "Pkg1")):
            source.set_attr(key, "name", value)
    target, _ = runner.execute_transformation(t, source)
    # Ignore the diagnostic's name-based inversion for this positive check.
    result = check_property_concrete(
        t, source, target, target.traces, replace(prop, name="Probe")
    )
    assert result.status == "holds" and result.checked_pre_matches > 0
    (variant,) = flatten_spec_for_property(spec, prop).variants
    full = replace(
        variant.spec, transformations=(flatten_transformation(t).transformation,)
    )
    for candidate in (variant.spec, full):
        for enabled in (False, True):
            config = SMTDirectConfig(
                optimize_target_slots=enabled,
                use_per_class_type_bounds=True,
                per_class_bound_mode="strict_theorem",
                dependency_mode="trace_attr_aware",
            )
            result = SMTDirectVerifier(candidate, config).verify_property(
                variant.property
            )
            assert result.result.name == "HOLDS" and result.is_complete
