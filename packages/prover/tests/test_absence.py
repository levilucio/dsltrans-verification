"""Static proofs, deliberate fallbacks and concrete scope checks."""

from dataclasses import replace
from pathlib import Path

import pytest

from dsltrans import absence, counting
from dsltrans.certificates import _check, _valid
from dsltrans.concrete_model import ConcreteModel
from dsltrans.model import Cardinality
from dsltrans.parser import parse_dsltrans
from dsltrans.runtime_engine import execute_transformation


@pytest.fixture
def runner(monkeypatch):
    monkeypatch.syspath_prepend(str(Path(__file__).resolve().parents[1] / "scripts"))
    import run_absence

    return run_absence


def test_full_examples_with_and_without_static_proofs(runner):
    tasks = list(runner.tasks())
    assert len(tasks) == 19
    for name, spec, p, want, _ in tasks:
        for enabled in (True, False):
            r, _ = runner.check(spec, p, enabled)
            assert r.is_complete and r.result.name == want, (name, p.name, r.message)
            if want == "VIOLATED":
                assert r.counterexample["nodes"] and r.counterexample["reason"]
            if p.name == "NeverReverse":
                assert (
                    "UNSAT" in r.message
                )  # Direction is not implied by trace membership.


def test_static_proofs_really_skip_solver(runner, monkeypatch):
    def no_solver(*args):
        pytest.fail("unnecessary production query")

    monkeypatch.setattr(counting, "ProductionQuery", no_solver)
    solved = set()
    for name, spec, p, want, _ in runner.tasks():
        if want != "HOLDS" or p.name == "NeverReverse":
            continue
        if p.cardinality.mode == "absent":
            for c in [
                p.cardinality,
                Cardinality("atmost", 0, p.postcondition.elements[0].id),
                Cardinality("exactly", 0, p.postcondition.elements[0].id),
            ]:
                result, _ = runner.check(spec, replace(p, cardinality=c), True)
                assert (
                    result.result.name == "HOLDS" and "Static absence" in result.message
                )
            solved.add(p.name)
        if p.name in {"PackageSchema", "OneLocalStudentGrant"}:
            result, _ = runner.check(spec, p, True)
            assert "Inferred traces" in result.message and result.is_complete
    assert solved == {
        "OnlyTeachers",
        "OnlyEnrolled",
        "LocalExclusion",
        "NoSelfGrant",
        "NoForeignSchema",
        "NoSelfLoop",
        "NoSelfArc",
    }


def test_scope_of_three_counterexamples(runner):
    samples = dict(runner.examples())
    for name in ("simplepdl2tina", "class2relational", "organization2accesscontrol"):
        s = parse_dsltrans((runner.EXAMPLES / (name + "_concrete.dslt")).read_text())
        model = samples[name]
        out, _ = execute_transformation(s.transformations[0], model)
        if name == "simplepdl2tina":
            # Both fresh transitions in the sequence rule trace to both work items.
            for work in ("a", "b"):
                assert len(out.get_traced_targets(work, "Transition")) == 3
                assert len(out.get_traced_targets(work, "Place")) == 2
        if name == "class2relational":
            schemas = out.get_traced_targets("p", "Schema")
            assert len(schemas) == 2
            assert (
                len(
                    {
                        e.target_id
                        for e in out.edges
                        if e.assoc_name == "root" and e.target_id in schemas
                    }
                )
                == 1
            )
        if name == "organization2accesscontrol":
            left = out.get_traced_targets("d", "Grant")
            right = out.get_traced_targets("e", "Grant")
            assert len(left) == len(right) == 1 and set(left).isdisjoint(right)
            assert not out.get_traced_targets("loop", "Grant")


def test_shared_account_does_not_transfer_an_arbitrary_student(runner):
    # The account has TWO origins of type Student. Enrollment of its first
    # origin does not imply enrollment of the other student.
    spec = parse_dsltrans("""
metamodel S {
    class Student {} class Course {}
    assoc sharing : Student[0..*] -- Student[0..*]
    assoc enrolled : Student[0..*] -- Course[0..*]
}
metamodel T {
    class Account {} class Grant {}
    assoc access : Grant[0..*] -- Account[1]
}
transformation Shared : S -> T {
    layer Base {
        rule JointAccount {
            match { any a : Student any b : Student direct shared : sharing -- a.b }
            apply { account : Account }
        }
    }
    layer Next {
        rule Enroll {
            match { any a : Student any c : Course direct en : enrolled -- a.c }
            apply { record : Grant account : Account link : access -- record.account }
            backward { account <--trace-- a }
        }
    }
}
property Personal {
    precondition { any s : Student any c : Course }
    without { direct missing : enrolled -- s.c }
    postcondition absent {
        account : Account record : Grant link : access -- record.account
        account <--trace-- s
        record <--trace-- c
    }
}
""")
    t, p = spec.transformations[0], spec.properties[0]
    reason, extra = absence.analyze(t, p)
    assert reason is None and ("record", "s") not in extra
    model = ConcreteModel()
    for name, cls in [("a", "Student"), ("b", "Student"), ("c", "Course")]:
        model.ensure_node(name, cls)
    model.add_edge("sharing", "a", "b")
    model.add_edge("enrolled", "a", "c")
    assert _valid(t.source_metamodel, model)
    assert _check(t, model, p).status == "violated"
    r, _ = runner.check(spec, p, True)
    assert r.result.name != "HOLDS"


def test_extra_unguarded_producer_blocks_proof(runner):
    # Retain the original guarded emitter and add a competing unguarded one.
    tasks = list(runner.tasks())
    _, original, p, _, _ = next(c for c in tasks if c[2].name == "OnlyEnrolled")
    _, mutant, _, _, _ = next(c for c in tasks if c[0] == "ignore enrollment")
    t = original.transformations[0]
    extra = next(
        r for r in mutant.transformations[0].all_rules if r.name == "Enrolled2Access"
    )
    last = t.layers[-1]
    layer = replace(last, rules=(*last.rules, replace(extra, id="Other", name="Other")))
    both = replace(t, layers=(*t.layers[:-1], layer))
    assert absence.analyze(both, p)[0] is None
    r, _ = runner.check(replace(original, transformations=(both,)), p, True)
    assert r.result.name == "VIOLATED"
