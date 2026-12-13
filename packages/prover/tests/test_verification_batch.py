"""Verify batch lifetime and exercise the real spawned worker on both bridge paths."""
import json
import os
from pathlib import Path
import subprocess
import sys
from unittest.mock import MagicMock

import pytest

ROOT = Path(__file__).resolve().parents[1]
BRIDGE = ROOT.parent / "web-app" / "server" / "scripts" / "dsltrans_bridge.py"


def test_reuse_and_exception_cleanup(monkeypatch):
    monkeypatch.syspath_prepend(str(ROOT / "scripts"))
    import run_cegar as runner

    context = MagicMock()
    monkeypatch.setattr(runner.multiprocessing, "get_context", lambda mode: context)
    pool = context.Pool.return_value.__enter__.return_value
    with pytest.raises(RuntimeError, match="abort"):
        with runner.verification_batch():
            runner._verify_with_fragment_isolated(K=2)
            runner._verify_with_fragment_isolated(K=3)
            raise RuntimeError("abort")
    context.Pool.assert_called_once_with(1, maxtasksperchild=100)
    assert pool.apply.call_count == 2
    context.Pool.return_value.__exit__.assert_called_once()
    runner._verify_with_fragment_isolated(K=4)
    assert context.Pool.call_count == 2


@pytest.mark.parametrize("stream", [False, True])
def test_bridge_batch(stream):
    spec = (ROOT / "examples" / "class2relational_concrete.dslt").read_text()
    command = "smt_direct_stream" if stream else "smt_direct"
    proc = subprocess.run(
        [sys.executable, str(BRIDGE), "--command", command],
        cwd=ROOT, env=dict(os.environ, PYTHONPATH=str(ROOT / "src")),
        input=json.dumps({"specText": spec, "workers": 2 if stream else 1}), text=True, capture_output=True,
        timeout=120, check=True,
    )
    if stream:
        events = [json.loads(line) for line in proc.stdout.splitlines()]
        rows = [e["result"] for e in events if e["event"] == "property_result"]
    else:
        rows = json.loads(proc.stdout)["results"]
    assert len(rows) == 29
    assert sum(row["result"] == "HOLDS" for row in rows) == 24
    assert sum(row["result"] == "VIOLATED" for row in rows) == 5
    assert all(row["is_complete"] for row in rows)
    diag = next(row for row in rows if row["property"] == "Diag_DataTypeExistsSchemaExists_ShouldFail")
    assert diag["result"] == "HOLDS" and "Stable projection" in diag["message"]
    assert diag["K"] is None  # Local proof, no global bound for this transformation.
