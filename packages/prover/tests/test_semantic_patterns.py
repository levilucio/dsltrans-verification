"""Cross-check emitted contracts on live and faulty transformations."""

from dataclasses import replace
from itertools import product
from pathlib import Path
from types import SimpleNamespace

import pytest

from dsltrans import absence, counting
from dsltrans.certificates import _check, _valid
from dsltrans.concrete_property_checker import check_property_concrete
from dsltrans.runtime_engine import execute_transformation

ROOT = Path(__file__).resolve().parents[1]


@pytest.fixture
def study(monkeypatch):
    monkeypatch.syspath_prepend(str(ROOT / "scripts"))
    monkeypatch.syspath_prepend(str(ROOT / "research"))
    from patterns import compiler, experiment
    from requirement_cases import topology
    from run_absence import examples, specimen

    return SimpleNamespace(
        c=compiler,
        e=experiment,
        examples=examples,
        specimen=specimen,
        topology=topology,
        plans={d: compiler.compile_plan(d) for d in experiment.DOMAINS},
    )


def test_all_contracts_activated(study):
    fixtures = dict(study.examples())
    s = fixtures["simplepdl2tina"]
    for k in ["a1", "a2"]:
        s.ensure_node(k, "Resource")
        s.add_edge("resources", "p", k)
    u = fixtures["university2itsystem"]
    u.ensure_node("d2", "Department")
    u.add_edge("depts", "u", "d2")
    u.ensure_node("second", "Student")
    u.add_edge("members", "d2", "second")
    fixtures["component2deployment"] = study.topology(
        "route", "A to B to C", ["ab", "bc"]
    ).witness()
    fixtures["pn2sc_init"] = study.specimen(
        {"n": "Net", "p": "Place", "q": "Place", "t": "Transition", "u": "Transition"},
        [
            ("places", "n", "p"),
            ("places", "n", "q"),
            ("transitions", "n", "t"),
            ("transitions", "n", "u"),
            ("inputArc", "p", "t"),
            ("outputArc", "t", "q"),
        ],
    )
    for domain, pl in study.plans.items():
        t = pl.spec.transformations[0]
        src = fixtures[domain]
        assert _valid(t.source_metamodel, src)
        for prop in pl.spec.properties:
            if not prop.name.startswith("CDSE"):
                continue
            r = _check(t, src, prop)
            assert r.status == "holds" and r.checked_pre_matches, (domain, prop.name, r)


def test_snapshots_and_sharing(study):
    for d, pl in study.plans.items():
        assert (study.e.OUT / (d + ".dslt")).read_text() == pl.blocks
        v, shared = study.c.verify(pl)
        with study.e.baseline(False):
            other, full = study.c.verify(pl, share=False)
        assert v == other == [(k, "HOLDS") for k in pl.groups]
        assert len(full) == sum(map(len, pl.groups.values()))
        assert len(shared) == len(set(n for group in pl.groups.values() for n in group))
        if d == "pn2sc_init":
            assert len(shared) == 11 and len(full) == 14


def test_mutations_replay(study):
    cases = list(study.e.mutants(study.plans))
    assert len(cases) == 9
    for op, k, pl in cases:
        for enabled in (False, True):
            with study.e.baseline(enabled):
                v, c = study.c.verify(pl, [k])
            assert v == [(k, "VIOLATED")], op
            assert any(r.counterexample for _, _, r in c)
            if op == "additional child":
                assert [r.result.name for _, _, r in c] == ["HOLDS"] * 4 + ["VIOLATED"]
            if op == "shared resource place":
                assert c[-1][-1].result.name == "VIOLATED"


def test_guard_unique_owner_needed(study):
    d = "university2itsystem"
    base = (study.c.EXAMPLES / (d + "_concrete.dslt")).read_text()
    p = study.plans[d]

    def analyze(pl):
        prop = next(p for p in pl.spec.properties if p.name == pl.groups["U2"][1])
        return absence.analyze(pl.spec.transformations[0], prop)[0]

    assert "Unique owner" in analyze(p)
    # A missing relationship from *this* department is insufficient when
    # the course can be offered by a different department as well.
    weak = base.replace(
        "containment assoc courses: Department[1]", "assoc courses: Department[0..*]"
    )
    assert weak != base and analyze(study.c.compile_plan(d, base=weak)) is None
    changed = base.replace("direct deptMember : members -- d.s", "")
    assert changed != base and analyze(study.c.compile_plan(d, base=changed)) is None


def test_child_requires_one_fresh_unary_site(study):
    pl = study.plans["pn2sc_init"]
    t = pl.spec.transformations[0]
    prop = next(p for p in pl.spec.properties if p.name == pl.groups["P3"][-1])
    assert counting.single_child(t, prop)
    assert not counting.single_child(
        t, replace(prop, postcondition=replace(prop.postcondition, trace_links=()))
    )
    layer = t.layers[0]
    r = layer.rules[0]
    for altered in [
        replace(r, match_elements=r.match_elements + t.all_rules[1].match_elements),
        replace(r, apply_links=r.apply_links * 2),
    ]:
        other = replace(
            t, layers=(replace(layer, rules=(altered, *layer.rules[1:])), *t.layers[1:])
        )
        assert not counting.single_child(other, prop)
    # Reused endpoints on the incidence rule have no such guarantee.
    link = next(p for p in pl.spec.properties if p.name == pl.groups["P5"][0])
    assert not counting.single_child(
        t, replace(link, cardinality=replace(link.cardinality, root="H"))
    )


def test_all_graphs_two_places_one_transition(study):
    pl = study.plans["pn2sc_init"]
    t = pl.spec.transformations[0]
    for bits in product([0, 1], repeat=4):
        arcs = [
            ("inputArc", "p", "t"),
            ("inputArc", "q", "t"),
            ("outputArc", "t", "p"),
            ("outputArc", "t", "q"),
        ]
        edges = [e for e, b in zip(arcs, bits) if b]
        src = study.specimen(
            {"n": "Net", "p": "Place", "q": "Place", "t": "Transition"},
            [("places", "n", "p"), ("places", "n", "q"), ("transitions", "n", "t")]
            + edges,
        )
        out, _ = execute_transformation(t, src)
        assert _valid(t.source_metamodel, src) and _valid(t.target_metamodel, out)

        def unique(x, cls):
            (y,) = out.get_traced_targets(x, cls)
            return y

        rep = {"t": unique("t", "HyperEdge"), **{p: unique(p, "OrState") for p in "pq"}}
        assert len(out.nodes) == 5 and len(set(rep.values())) == 3
        assert {
            (e.source_id, e.target_id) for e in out.edges if e.assoc_name == "next"
        } == {(rep[x], rep[y]) for _, x, y in edges}
        for p in "pq":
            assert out.has_edge("contains", rep[p], unique(p, "Basic"))
        for prop in pl.spec.properties:
            assert check_property_concrete(t, src, out, out.traces, prop).status in (
                "holds",
                "precondition_never_matched",
            )


def test_unknown_not_success(study):
    def answer(name, complete, witness=None):
        return SimpleNamespace(
            result=SimpleNamespace(name=name),
            is_complete=complete,
            counterexample=witness,
        )

    u = answer("UNKNOWN", False)
    proved = answer("HOLDS", True)
    assert study.c.conjunction([u, proved]) == "UNKNOWN"
    assert study.c.conjunction([answer("HOLDS", False)]) == "UNKNOWN"
    assert study.c.conjunction([u, answer("VIOLATED", True, {"id": 1})]) == "VIOLATED"
    with pytest.raises(ValueError):
        study.c.conjunction([])


def test_controlled_forms(study):
    c = study.c
    assert (
        len(
            c.expand(
                "pn2sc_init",
                "For each place P, the chart shall contain exactly one OR state O for P.",
            )
        )
        == 1
    )
    assert (
        len(
            c.expand(
                "pn2sc_init",
                "Each place shall have its own OR state containing only its corresponding basic state.",
            )
        )
        == 5
    )
    with pytest.raises(ValueError):
        c.expand(
            "pn2sc_init",
            "Each place shall have its own OR state containing only its corresponding hyperedge.",
        )


def test_distinguishing_readings(study):
    from patterns.readings import investigate

    pairs = list(investigate())
    assert len(pairs) == 4
    for case in pairs:
        assert case["weaker"]["result"] == "HOLDS"
        assert case["stronger"]["result"] == "VIOLATED"
        assert case["stronger"]["witness"]["nodes"]
