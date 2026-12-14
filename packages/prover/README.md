# DSLTrans Symbolic Execution Prover

The prover checks positive graph contracts, counts of distinct target objects and forbidden patterns over DSLTrans transformations. See the [counting syntax, requirements and benchmarks](examples/counting/README.md) and [Lean proofs](../../lean/README.md#counting-and-absence). See the [proposed mathematical correction](docs/cutoff-repair.pdf) and its [LaTeX source](docs/cutoff-repair.tex). This note supersedes the earlier unrestricted cutoff and layer-deletion arguments for unique backward resolution.

The [absence experiment](examples/absence/README.md) compares static inference with the solver on 14 new requirements and five controls. It includes examples where counting per source object and counting per pair of endpoints give different answers.

[From domain language to DSLTrans properties](docs/natural-language-requirements.md) uses two BPMN alternatives to explore how a Petri net expert can review a proposed translation requirement and spot gaps in its formalization.

[Controlled English and semantic patterns](research/README.md) includes the external study, executable Petri net initialization, proof benchmarks and distinguishing examples.

## Directory Structure

- **`docs/`**: Documentation and formal theory.
  - **`theory/`**: Historical mathematical background, including the earlier Cutoff Theorem explanation (`cutoff_explanation.tex`), fragment monotonicity, and limitations.
  - **`evaluation/`**: Results from cross-validation, stress testing, mutation testing, and correctness assessments.
- **`src/dsltrans/`**: The core implementation of the DSLTrans engine.
  - `smt_direct.py`: The direct SMT-based property prover.
  - `cutoff.py`: Implementation of the cutoff bound computation and fragment selection.
  - `runtime_engine.py`: The concrete execution engine for DSLTrans.
  - `parser.py`, `lexer.py`, `model.py`: Front-end for parsing `.dslt` files.
- **`tests/`**: Unit and integration tests for the engine.
- **`scripts/`**: Runners for stress tests, cross-validation, and CEGAR loops.
- **`examples/`**: Canonical DSLTrans specifications used for evaluation (e.g., `class2relational`, `persons`, `uml2java`).

## Interpreting a result

Adding source objects can introduce a second backward candidate and disable a firing. In [the regression family](tests/test_cutoff_repair.py), the old search budget is 12. The smallest violating input contains one A and 16 B objects, one for each distinct tag. Every lookup then has two candidates and no Y is produced.

For an eligible positive property in proof mode, the final checker uses the full transformation of the selected proof specification, independently of SMT slicing and slot allocation.

- **HOLDS** requires a joint positive witness for each possible pre-match. The checker enumerates concrete types and observed values, retains rules whose effects persist under input extensions and considers every earlier producer when checking uniqueness. It branches over shared and fresh mandatory neighbours when the initial witness is insufficient.
- **VIOLATED** requires concrete execution on a legal source, with no bound on target slots. One replayed counterexample is conclusive even without a global cutoff.
- **UNKNOWN** means that neither conclusion was established. The checker limits source cases and finite valuations to 4,096, expansions to 64 nodes and estimated rule binding tuples to 100,000 per execution. The solver timeout is separate.

The proof assumes local, total expressions, typed graphs with association multiplicities and single-parent acyclic containment, and no additional global input constraints. Transfer from an abstract proof specification to a concrete domain requires a separate argument. With `use_cutoff=False` or outside the default fragment (including patterns over five nodes on either side), direct results are bounded and `is_complete=False`.

## API change

`compute_cutoff_bound` and `compute_cutoff_bound_detailed(...).bound` return a total source bound only for a stable transformation with acyclic reachable mandatory dependencies. Otherwise they return `None`. A local proof can still succeed. Use `compute_search_budget` and `compute_search_budget_detailed` for the previous sizing estimates. The legacy `strict_theorem` setting selects a search profile only. In the hybrid response, `candidate` and `search_budget` describe search, while `result`, `is_complete` and `K` describe validation.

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
