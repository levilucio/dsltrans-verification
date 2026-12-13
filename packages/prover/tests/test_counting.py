"""Regressions for distinct target counts and negative contexts."""

import json
import os
from pathlib import Path
import subprocess
import sys
import pytest

from dsltrans.concrete_property_checker import _find_bindings
from dsltrans.parser import parse_dsltrans, ParseError
from dsltrans.smt_direct import SMTDirectConfig, SMTDirectVerifier
from dsltrans.spec_writer import render_spec

ROOT = Path(__file__).resolve().parents[1]
BRIDGE = ROOT.parent / "web-app/server/scripts/dsltrans_bridge.py"


@pytest.fixture
def samples(monkeypatch):
    monkeypatch.syspath_prepend(str(ROOT / "scripts"))
    import run_counting

    return run_counting


def verify(spec, p=None, **options):
    return SMTDirectVerifier(spec, SMTDirectConfig(**options)).verify_property(
        p or spec.properties[0]
    )


def simple(
    mode,
    clause="",
    pre="precondition { any a : A }",
    trace="x <--trace-- a y <--trace-- a",
):
    return parse_dsltrans(f"""
metamodel S {{ class A {{ enabled : Bool }} }}
metamodel T {{ class X {{}} class Y {{}} }}
transformation Transform : S -> T {{ layer L {{
    rule R {{ match {{ any a : A {clause} }} apply {{ x : X y1 : Y y2 : Y }} }}
}} }}
property Test {{ {pre} postcondition {mode} {{ x : X y : Y {trace} }} }}
""")


@pytest.mark.parametrize(
    "mode,expected",
    [
        ("exactly 1 x", "HOLDS"),
        ("exactly 2 y", "HOLDS"),
        ("atleast 0 x", "HOLDS"),
        ("atleast 2 x", "VIOLATED"),
        ("atmost 1 y", "VIOLATED"),
        ("exactly 0 x", "VIOLATED"),
        ("absent", "VIOLATED"),
    ],
)
def test_distinct_roots_can_share_auxiliaries(mode, expected):
    r = verify(simple(mode))
    assert r.is_complete and r.result.name == expected, r.message
    if expected == "VIOLATED":
        assert len(r.counterexample["nodes"]) == 1


def test_absent_without_pre_and_inconclusive_replay():
    assert verify(simple("absent", pre="", trace="")).result.name == "VIOLATED"
    r = verify(simple("absent", "where a.enabled == true"))
    assert r.result.name == "UNKNOWN" and not r.is_complete and not r.counterexample
    assert verify(simple("exactly 1 x"), use_cutoff=False).result.name == "UNKNOWN"


def test_invalid_contracts(samples):
    for mode in ("exactly 1 z", "atleast -1 x", "atmost 1"):
        with pytest.raises(ParseError):
            simple(mode)
    with pytest.raises(ParseError):
        parse_dsltrans(
            samples.counted(samples.CAMPUS).replace(
                "excluded : enrolled -- s.c", "excluded : enrolled -- s.unknown"
            )
        )


def test_threshold_and_cutoff(samples):
    r = verify(samples.threshold(1, 0))
    assert r.result.name == "VIOLATED" and len(r.counterexample["nodes"]) == 3
    assert r.cutoff_K == 5
    assert verify(samples.threshold(12, 12)).result.name == "HOLDS"
    assert verify(samples.threshold(64, 0)).result.name == "UNKNOWN"


def test_requirements_roundtrip_and_match_order(samples):
    for domain in (samples.DEPLOY, samples.CAMPUS):
        text = samples.counted(domain)
        assert (samples.OUT / (domain + ".dslt")).read_text() == text
        spec = parse_dsltrans(text)
        assert parse_dsltrans(render_spec(spec)).properties == spec.properties
        for c in samples.cases():
            if c.domain != domain:
                continue
            p = next(x for x in spec.properties if x.name == c.name + "Unique")
            pre = p.precondition
            args = (
                spec.transformations[0].source_metamodel,
                c.witness(),
                pre.elements,
                pre.links,
                pre.constraint,
            )

            def normalize(rows):
                return sorted(tuple(sorted(b.items())) for b in rows)

            assert normalize(_find_bindings(*args)) == normalize(
                _find_bindings(*args, reorder=True)
            )


@pytest.mark.parametrize(
    "case,contract,change",
    [
        ("U10Separate", "OnlyEnrolled", "ignore enrollment"),
        ("D01Relay", "NoDuplicate", "duplicate connectors"),
    ],
)
def test_new_mutation_coverage(samples, case, contract, change):
    fixture = next(c for c in samples.cases() if c.name == case)
    spec = parse_dsltrans(samples.counted(fixture.domain))
    p = next(p for p in spec.properties if p.name == contract)
    for model, wanted in ((spec, "holds"), (samples.mutate(spec, change), "violated")):
        result, _ = samples.concrete(model, fixture, p)
        assert result.checked_pre_matches == 2 and result.status == wanted
        r = verify(model, p)
        assert r.result.name == wanted.upper() and r.is_complete, r.message


def test_bridge_keeps_exclusions(samples):
    proc = subprocess.run(
        [sys.executable, str(BRIDGE), "--command", "smt_direct"],
        cwd=ROOT,
        env=dict(os.environ, PYTHONPATH=str(ROOT / "src")),
        input=json.dumps({"specText": samples.counted(samples.CAMPUS), "workers": 1}),
        text=True,
        capture_output=True,
        timeout=60,
        check=True,
    )
    rows = json.loads(proc.stdout)["results"]
    only = next(r for r in rows if r["property"] == "OnlyEnrolled")
    assert only["result"] == "HOLDS" and only["is_complete"] and only["K"] == 449
