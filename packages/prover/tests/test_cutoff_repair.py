"""Theorem 4.1 counterexample and tests of the replacement proof obligations."""

from pathlib import Path

import pytest

from dsltrans.certificates import certify
from dsltrans.concrete_model import ConcreteModel
from dsltrans.concrete_property_checker import check_property_concrete
from dsltrans.cutoff import (
    check_fragment,
    compute_cutoff_bound,
    compute_cutoff_bound_detailed,
    compute_search_budget,
)
from dsltrans.parser import parse_dsltrans
from dsltrans.runtime_engine import execute_transformation
from dsltrans.smt_direct import SMTDirectConfig, SMTDirectVerifier


def family(n):
    classes = " ".join(f"class X{i} {{}}" for i in range(n))
    creators = []
    readers = []
    for i in range(n):
        creators.append(f"""
        rule Base{i} {{ match {{ any a : A }} apply {{ x : X{i} }} }}
        rule Extra{i} {{ match {{ any a : A any b : B where b.tag == {i} }}
                        apply {{ x : X{i} }} }}""")
        readers.append(f"""
        rule Read{i} {{ match {{ any a : A }} apply {{ x : X{i} y : Y }}
                       backward {{ x <--trace-- a }} }}""")
    return parse_dsltrans(f"""
metamodel S {{ class A {{}} class B {{ tag: Int[0..{n - 1}] }} }}
metamodel T {{ class Y {{}} {classes} }}
transformation Tr : S -> T {{
    layer Create {{ {"".join(creators)} }}
    layer Use {{ {"".join(readers)} }}
}}
property AlwaysY {{ precondition {{ any a : A }} postcondition {{ y : Y y <--trace-- a }} }}
""")


def witness(n):
    source = ConcreteModel()
    source.ensure_node("a", "A")
    for i in range(n):
        source.ensure_node(f"b{i}", "B")
        source.set_attr(f"b{i}", "tag", i)
    return source


@pytest.mark.parametrize("optimized", [False, True])
def test_counterexample_exceeds_legacy_minimum(optimized):
    spec = family(16)
    t, p = spec.transformations[0], spec.properties[0]
    assert check_fragment(t, p)[0]
    assert compute_search_budget(t, p) == 12
    assert compute_cutoff_bound(t, p) is None
    assert compute_cutoff_bound_detailed(t, p).bound is None
    for n in (0, 12, 15, 16):
        model = witness(n)
        out, _ = execute_transformation(t, model)
        assert len(out.get_traced_targets("a", "Y")) == 16 - n
        assert check_property_concrete(t, model, out, out.traces, p).status == (
            "holds" if n < 16 else "violated"
        )
    config = SMTDirectConfig(
        optimize_target_slots=optimized,
        use_per_class_type_bounds=True,
        per_class_bound_mode="strict_theorem",
    )
    r = SMTDirectVerifier(spec, config).verify_property(p)
    assert r.result.name == "VIOLATED" and r.is_complete and r.cutoff_K is None
    nodes = r.counterexample["nodes"]
    assert len(nodes) == 17
    assert {v["attributes"]["tag"] for v in nodes.values() if v["class"] == "B"} == set(
        range(16)
    )


def test_hybrid_checks_omitted_producers(monkeypatch):
    monkeypatch.syspath_prepend(str(Path(__file__).resolve().parents[1] / "scripts"))
    from run_hybrid_cegar_stress import verify_property_hybrid

    s = family(16)
    r = verify_property_hybrid(s, s.properties[0], timeout_ms=5000)
    assert r["K"] is None
    assert r["result"] == "VIOLATED" and r["is_complete"]
    assert len(r["counterexample"]["nodes"]) == 17


def test_probe_limit_never_proves_absence(monkeypatch):
    import dsltrans.certificates as cc

    monkeypatch.setattr(cc, "MAX_PROBE_NODES", 4)
    s = family(16)
    r = SMTDirectVerifier(s).verify_property(s.properties[0])
    assert r.result.name == "UNKNOWN" and not r.is_complete
    assert "creation sites" in r.message


def test_duplicate_candidates_from_one_creation_site():
    spec = parse_dsltrans("""
        metamodel S { class A {} class B {} }
        metamodel T { class X {} class Y {} }
        transformation Tr : S -> T {
            layer L { rule Make { match { any a : A any b : B } apply { x : X } } }
            layer R { rule Read { match { any a : A } apply { y : Y x : X } backward { x <--trace-- a } } }
        }
        property P { precondition { any a : A any b : B } postcondition { y : Y y <--trace-- a } }
    """)
    t, p = spec.transformations[0], spec.properties[0]
    assert compute_cutoff_bound(t, p) is None
    # Two distinct B objects yield two candidate X objects via the same rule.
    # In particular the fresh Y preceding the unsuccessful reuse must not leak.
    m = ConcreteModel()
    for key, cls in [("a", "A"), ("b", "B"), ("c", "B")]:
        m.ensure_node(key, cls)
    target, _ = execute_transformation(t, m)
    assert [n.class_name for n in target.nodes.values()] == ["X", "X"]
    assert certify(t, p).result != "HOLDS"


def test_guard_compatibility_is_not_implication():
    s = parse_dsltrans("""
        metamodel S { class A { enabled: Bool } }
        metamodel T { class X {} }
        transformation Tr : S -> T {
            layer L { rule Make { match { any a : A where a.enabled == true } apply { x : X } } }
        }
        property P { precondition { any a : A } postcondition { x : X x <--trace-- a } }
    """)
    for use_cutoff in (True, False):
        r = SMTDirectVerifier(
            s, SMTDirectConfig(use_cutoff=use_cutoff, bound=1)
        ).verify_property(s.properties[0])
        assert r.result.name == "VIOLATED" and r.is_complete == use_cutoff


def test_mandatory_multiplicity_and_fresh_or_shared_neighbours():
    text = """
        metamodel S { class A {} class B {} assoc needs : A[0..*] -- B[2] }
        metamodel T { class X {} }
        transformation Tr : S -> T {
            layer L { rule Make { match { any a : A any b : B direct l : needs -- a.b } apply { x : X } } }
        }
        property P { precondition { any a : A any b : B }
                     postcondition { x : X x <--trace-- a x <--trace-- b } }
    """
    s = parse_dsltrans(text)
    t, p = s.transformations[0], s.properties[0]
    assert compute_cutoff_bound(t, p) == 4
    result = certify(t, p)
    assert result.result == "VIOLATED" and len(result.witness["nodes"]) == 4
    # Existing b need not be either of the two forced neighbours.
    s = parse_dsltrans(text.replace("x <--trace-- b", ""))
    assert certify(s.transformations[0], s.properties[0]).result == "HOLDS"


def test_source_bound_never_caps_target_creations():
    s = parse_dsltrans("""
        metamodel S { class A {} }
        metamodel T { class X {} class Y {} }
        transformation Tr : S -> T {
            layer L { rule Make { match { any a : A } apply { x1 : X x2 : X x3 : X } } }
        }
        property P { precondition { any a : A } postcondition { y : Y } }
    """)
    t, p = s.transformations[0], s.properties[0]
    assert compute_cutoff_bound(t, p) == 1
    r = SMTDirectVerifier(s).verify_property(p)
    assert r.is_complete and r.result.name == "VIOLATED"


def test_cycle_is_not_a_finite_closure_certificate():
    s = parse_dsltrans("""
        metamodel S { class A {} assoc next : A[0..*] -- A[1] }
        metamodel T { class X {} }
        transformation Tr : S -> T {
            layer L { rule Make { match { any a : A } apply { x : X } } }
        }
        property P { precondition { any a : A } postcondition { x : X x <--trace-- a } }
    """)
    t, p = s.transformations[0], s.properties[0]
    assert compute_cutoff_bound(t, p) is None
    assert certify(t, p).result == "HOLDS"  # A local proof needs no closure.
