"""Small differential checks against the unrestricted target encoding."""
from dataclasses import replace

import pytest

from dsltrans.model import BinOp, IntLit, VarRef
from dsltrans.parser import parse_dsltrans
from dsltrans.smt_direct import CheckResult, SMTDirectConfig, SMTDirectVerifier


def _check(spec, expected, *, bound=2, **kwargs):
    results = []
    for enabled in (False, True):
        config = SMTDirectConfig(
            bound=bound, use_cutoff=False, optimize_target_slots=enabled, **kwargs
        )
        result = SMTDirectVerifier(spec, config).verify_property(spec.properties[0])
        assert result.result == expected, result.message
        assert result.bound_used == bound
        results.append(result)
    return results


SIMPLE = """
metamodel S { class A {} }
metamodel T { class X {} }
transformation Tr : S -> T {
    layer L {
        rule Make { match { any a : A } apply { x : X } }
    }
}
property P {
    precondition { any a : A }
    postcondition { x : X x <--trace-- a }
}
"""


@pytest.mark.parametrize("incremental", [False, True])
@pytest.mark.parametrize("lazy", [False, True])
def test_canonical_slots_preserve_nonzero_trace_indices(incremental, lazy):
    before, after = _check(
        parse_dsltrans(SIMPLE), CheckResult.HOLDS,
        use_incremental_property_check=incremental,
        lazy_target_world_refinement=lazy,
    )
    assert before.stats.post_full_bindings == 4
    assert after.stats.post_full_bindings == 2


def test_observable_target_index_keeps_unrestricted_assignments():
    spec = parse_dsltrans(SIMPLE)
    prop = spec.properties[0]
    # The source at slot 0 may create its target in slot 1.
    prop = replace(
        prop,
        precondition=replace(prop.precondition, constraint=BinOp("==", VarRef("a"), IntLit(0))),
        postcondition=replace(prop.postcondition, constraint=BinOp("==", VarRef("x"), IntLit(0))),
    )
    _check(replace(spec, properties=(prop,)), CheckResult.VIOLATED)


def test_over_capacity_keeps_all_assignments_for_partial_firings():
    # Four potential creations, two target slots. Only one source need exist.
    spec = parse_dsltrans(SIMPLE.replace("apply { x : X }", "apply { x : X y : X }"))
    before, after = _check(spec, CheckResult.HOLDS)
    assert before.stats.post_full_bindings == after.stats.post_full_bindings == 4


def test_injective_same_type_binding_count():
    spec = parse_dsltrans(SIMPLE.replace("match { any a : A }", "match { any a : A any b : A }"))
    # The second source may be absent. Two injective bindings fit in two slots.
    _check(spec, CheckResult.VIOLATED)


@pytest.mark.parametrize("previous_layer", [False, True])
def test_reuse_needs_a_producer_in_an_earlier_layer(previous_layer):
    split = "} layer Second {" if previous_layer else ""
    spec = parse_dsltrans("""
        metamodel S { class A {} }
        metamodel T { class X {} class Y {} }
        transformation Tr : S -> T {
            layer First {
                rule Make { match { any a : A } apply { x : X } }
                SPLIT
                rule Reuse {
                    match { any a : A }
                    apply { x : X y : Y }
                    backward { x <--trace-- a }
                }
            }
        }
        property P {
            precondition { any a : A }
            postcondition { y : Y y <--trace-- a }
        }
    """.replace("SPLIT", split))
    _check(spec, CheckResult.HOLDS if previous_layer else CheckResult.VIOLATED)


def test_connected_join_with_sparse_nonzero_slots():
    spec = parse_dsltrans("""
        metamodel S { class A {} }
        metamodel T {
            class X {} class Y {} class Z {} class W {}
            assoc xy : X[0..*] -- Y[0..*]
            assoc yz : Y[0..*] -- Z[0..*]
            assoc zw : Z[0..*] -- W[0..*]
        }
        transformation Tr : S -> T {
            layer L {
                rule Make {
                    match { any a : A }
                    apply {
                        x : X y : Y z : Z w : W
                        l : xy -- x.y m : yz -- y.z n : zw -- z.w
                    }
                }
            }
        }
        property P {
            precondition { any a : A }
            postcondition {
                x : X y : Y z : Z w : W
                x <--trace-- a w <--trace-- a
                l : xy -- x.y m : yz -- y.z n : zw -- z.w
            }
        }
    """)
    _check(spec, CheckResult.HOLDS)
