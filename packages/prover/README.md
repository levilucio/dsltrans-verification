# DSLTrans Symbolic Execution Prover

This repository contains the essential artifacts for the symbolic and concrete execution of DSLTrans model transformations. It is a self-contained extraction of the core formal verification engine, focusing on the mathematically grounded bounded model checking approach (the "Cutoff Theorem").

## Directory Structure

- **`docs/`**: Documentation and formal theory.
  - **`theory/`**: Mathematical foundations, including the Cutoff Theorem explanation (`cutoff_explanation.tex`), fragment monotonicity, and limitations.
  - **`evaluation/`**: Results from cross-validation, stress testing, mutation testing, and correctness assessments.
- **`src/dsltrans/`**: The core implementation of the DSLTrans engine.
  - `smt_direct.py`: The direct SMT-based property prover.
  - `cutoff.py`: Implementation of the cutoff bound computation and fragment selection.
  - `runtime_engine.py`: The concrete execution engine for DSLTrans.
  - `parser.py`, `lexer.py`, `model.py`: Front-end for parsing `.dslt` files.
- **`tests/`**: Unit and integration tests for the engine.
- **`scripts/`**: Runners for stress tests, cross-validation, and CEGAR loops.
- **`examples/`**: Canonical DSLTrans specifications used for evaluation (e.g., `class2relational`, `persons`, `uml2java`).

## Key Concepts

The prover verifies properties of the form `Precondition => Postcondition` over model transformations. For the supported positive existence/traceability fragment, it uses a **Cutoff Theorem** to guarantee completeness: if no counterexample is found within the theorem-valid bound `K`, the property holds for all possible input models of any size.

The verification targets a specific fragment of DSLTrans (F-LNR) and bounded positive/traceability properties (G-BPP) to ensure decidability and tractability. Heuristic runs that use capped cutoffs, per-class type bounds, or stress/evaluation scripts should be read as bounded empirical evidence unless they explicitly report theorem-complete status.

## Running the Prover

You can use the provided scripts to run the evaluation campaigns:

```bash
# Run cross-validation (symbolic vs concrete execution)
PYTHONPATH=src python scripts/run_cross_validation.py

# Run stress tests
PYTHONPATH=src python scripts/run_all_stress_report.py
```

## Running Tests

To run the test suite:

```bash
PYTHONPATH=src pytest tests/
```

## Current Focus

The current focus is on keeping the theory, implementation, and evaluation artifacts aligned: theorem-backed claims should be stated only for theorem-valid runs in the positive/traceability fragment, while heuristic or capped runs should be reported explicitly as incomplete evidence.

## Target allocation and worker reuse

The direct verifier enables `optimize_target_slots` by default. To compare a result with the unrestricted encoding, pass `optimize_target_slots=False` to `SMTDirectConfig` or `verify_direct`. Both paths retain the configured cutoffs, containment policy and solver limits.

For structural postconditions the encoder counts potential fresh creations per target class. If each creation fits in a distinct slot, the encoder assigns a slot to each rule, injective source binding and fresh apply element. This choice uses the fact that fresh creations cannot alias and that a consistent renaming of target objects preserves structural observations. A class with insufficient capacity keeps every slot choice. Postcondition constraints can observe numeric indices, so they disable slot assignment and source symmetry reduction.

The encoder also discards backward candidates that lack a required earlier trace producer. Postcondition joins keep the original indices of supported slots. The solver still checks actual firings, trace visibility and target closure. Counterexample numbering and the refinement path can change.

For structural properties with repeated source types, existential counterexample search can rename the source world and the pre-match together. Every injective match can use slots 0, 1, … within each type. This reduction requires unobservable indices. Rule guards, attribute assignments, match filters and pre/post constraints disable it. Use `canonical_pre_bindings=False` for differential tests. This reduction applies to symbolic search over possible worlds. The concrete checker still visits every pre-match on its fixed input.

For classes with dedicated creation slots, the firing literal also determines existence. Traces use earlier producers directly. Only target association cells with potential producers receive SMT variables. Other cells are false by target closure. Inheritance pruning now retains contributing producers and their dependencies when no single rule can supply a joint witness.

The hybrid runner and Python bridge reuse one spawned process by default. Use `--workers 3` on the hybrid runner, or send `"workers": 3` in the Python bridge JSON for `smt_direct` or `smt_direct_stream`. The range is 1–8. Each property and its refinements run in one worker with fresh solvers. Workers recycle after 100 tasks. Both confirmation passes remain enabled. Streaming preserves specification order, so an early slow job can delay subsequent results. More workers use more memory. The bridge reuses the validated abstraction on cap retries.

## Requirements and stress tests

The [requirements benchmark](examples/requirements/README.md) maps 24 English statements to executable graph properties, checks concrete witnesses and tests eight seeded transformation changes. It distinguishes complete checks from bounded searches. Run from this directory.

```bash
PYTHONPATH=src python scripts/run_requirements.py
PYTHONPATH=src python scripts/run_hybrid_cegar_stress.py --workers 3 --specs bpmn2petri_concrete.dslt --out /tmp/hybrid.md
```

Run the differential and bridge tests from this directory with the development dependencies installed.

```bash
PYTHONPATH=src python -m pytest -q tests/
```
