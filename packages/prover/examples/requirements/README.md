# What does a transformation requirement actually guarantee?

A relay can disconnect a route even when both individual hops look correct. A course service can grant every required permission while also giving every student access to every course. This benchmark uses those distinctions to test two existing transformations.

The 24 statements are proposed requirements written for these examples. They are hand-formalized, with named graph nodes and links, in [requirement_cases.py](../../scripts/requirement_cases.py). The generator emits the DSLTrans text and a minimal input instance from the same description. Each property checks a positive implication. For **every** injective match of the input pattern there must be **one joint witness** of the whole output pattern, including the stated trace links. Extra outputs are permitted. Separate pre-matches can have different witnesses.

- [Deployment properties](component2deployment.dslt) cover 13 scenarios. All components and dependencies belong to one model. Each dependency needs a contained connector with the correct direction and provenance. Roles such as publisher or standby describe positions in the graph. The graph says nothing about delivery time, failure detection or successful failover.
- [University properties](university2itsystem.dslt) cover 11 scenarios. Courses have named professors in the hosting department. Accounts belong to the corresponding group. Students are local except in U09. The properties check recorded grants, ownership where required, and resource identity. They cannot establish enforcement by a running service or revocation after a later change.

[Coverage matrix](coverage.csv) gives every statement, graph sizes, concrete pre-match count, symbolic result, completeness, cutoff and largest per-class bound. These examples have no external requirements inventory. The counts measure the cases here, without estimating coverage of an entire application.

## Evidence

| Outcome | Cases | Interpretation |
| --- | --- | --- |
| Complete HOLDS | D00, D02, D03, U01, U02 | Stable projection verified |
| Bounded HOLDS | D01, D04–D09, D11–D12, U03–U08, U10–U11 | No counterexample within the computed per-class bounds |
| VIOLATED | D10, U09 | Concrete execution reproduces both failures. D10 is in the cutoff profile, U09 is outside it |

Each of the 24 inputs triggered its precondition. Symbolic and concrete results agreed on all cases. A concrete pass establishes only what happened on that input. The direct verifier uses the default five-node limit on each side for cutoff eligibility. The 18 larger cases use bounded search with a fallback limit of 1024 and per-class bounds. For example, D12 uses 16 input nodes, 16 output nodes, 31 links on each side and 32 traces. Its reported bound of 798 is the largest computed class capacity, not a count of input objects. Use this runner for large cases because the hybrid proof interface requires fragment-valid properties.

**Two requirements need a domain decision.** D10 asks for a self-loop. The metamodel permits identical ends, but Edge2Edge binds two distinct component nodes. U09 asks for access across departments. Enrolled2Access requires the student and course in the same department. If these cases should be excluded, make the restriction explicit in the input contract. Otherwise the corresponding rules need to change. The original transformations are unchanged.

## Why size matters

In D00, each dependency needs a connector between corresponding deployed nodes. In D01, the destination of the first hop and the origin of the next must be **the same deployed node**. The split-relay mutant creates a fresh destination for each hop. On one input with two dependencies, D00 passes twice and D01 fails. The solver also reports complete HOLDS for D00 on this mutant. All ten original positive deployment properties pass on the D01 input with reversed connections because they only require the deployment root. D01 detects the reversal.

U08 requires two students to retain their accounts across two courses taught by different professors. One output pattern binds 14 nodes, 21 links and 20 traces. It includes both owners, both staff grants and four student grants. Checking a separate existential statement for each grant would lose the shared-account constraint.

## How much of the English requirement is covered?

[Mutation matrix](mutations.csv) lists every detecting property for each seeded change. We ran each mutant on all baseline-passing witnesses in its domain and also ran SMT on one designated probe per mutant. D10 and U09 are excluded from mutation credit. Six of eight changes were detected. This ratio describes those eight faults only.

| Candidate requirement | What the graph checks | What the experiment found |
| --- | --- | --- |
| Keep the route connected through the relay | Direction, containment, same intermediate node, traces | Reversed ends, missing containment and split relay detected |
| Keep course ownership and access together | Named resource, instructor and student accounts, distinct grants | Missing owner, missing staff access and missing student access detected |
| Create **exactly one** connector per dependency | At least one correctly linked connector | Duplicate connectors survive. A separate concrete trace-count check fails on D01 |
| Give student access **only** for enrolled courses | Each required grant is present | Omitting the enrollment condition survives. A separate concrete check follows resource and account traces to find unauthorized pairs on U10 |

The last two clauses require ruling out extra facts. A useful next experiment is to search for a duplicate pair of connectors sharing a dependency, and for a student grant lacking an enrollment. Retain the independent concrete checks as controls. Establish the cutoff argument for any negative conditions before calling the extension complete.

## Reproduce

From `packages/prover` with the project dependencies installed, run the following commands.

```bash
PYTHONPATH=src python scripts/run_requirements.py
PYTHONPATH=src python -m pytest -q tests/
```

The runner regenerates all four files in memory and compares them with this directory. Use `--write` to update the fixtures intentionally. A missing pre-match, symbolic disagreement, unknown result or changed fixture fails the run. The symbolic checks use Z3 4.13.0.0, a 10 s solver timeout, strict per-class mode and trace/attribute-aware dependencies. The timeout applies to solver calls. Formula construction is separate.

### Historical timings for ace8e78 against d4959a5

Single-process direct verification, median of three fresh Python 3.12 processes per version, timed around `verify_property` after parsing the same generated deployment file. Both versions use the runner configuration. Results and bounds were identical for the following bounded checks. Timings depend on the machine.

| Property | Previous | Updated | Speedup | Pre-match bindings before → after |
| --- | ---: | ---: | ---: | ---: |
| D01 relay | 347.5 ms | 54.5 ms | 6.4× | 12 → 1 |
| D04 fan-out | 2295.6 ms | 70.0 ms | 32.8× | 144 → 1 |
| D07 diamond | 11033.7 ms | 96.0 ms | 114.9× | 576 → 1 |

D12 took about 1.02 s in two updated runs. No baseline ratio is claimed for D12. Rule encoding accounted for about 0.75 s and Z3 checking for 0.02–0.03 s. The next performance target is avoiding repeated construction of rule bindings and backward-link choices.

### Historical regression checks at ace8e78

The Python bridge processed 443 properties across persons, class2relational, bpmn2petri, mega_stress_78rules_100props and ultra_stress_200rules_300props. A single wall-clock comparison including process startup took 46.63 s before, 34.43 s after with one worker and 16.50 s with three. These are indicative local totals. Both updated worker counts agreed on verdicts and completeness.

The inheritance fix changes one verdict in that campaign and one in a separate direct cutoff run of 240 properties. Both changed from VIOLATED to HOLDS. The tests replay concrete witnesses and compare the pruned and full flattened transformations with target optimization enabled and disabled.

- **Diag_DataTypeExistsSchemaExists_ShouldFail** requires a rooted package that already triggers schema creation. The historical diagnostic name is misleading. At ace8e78 the hybrid result was marked incomplete. The direct checks of the flattened transformation report complete HOLDS.
- **ProfCourseElementsExist** requires a staff account and course resource in different department contexts. Separate rules produce them. Earlier pruning could discard all rules when no individual rule matched the entire graph.

### Cutoff repair compared with ace8e78

The same 443 bridge verdicts were reproduced with three workers (237 HOLDS, 206 VIOLATED). The schema diagnostic now has an independent positive proof. Total wall time including startup was 24.56 s, up from 16.50 s in the earlier local run. These are single measurements. In a separate, overlapping direct run of 240 properties, the schema diagnostic changed from VIOLATED to HOLDS. The final direct counts were 149 HOLDS and 91 VIOLATED. Neither campaign returned UNKNOWN. The 24 requirements retained their verdicts. The coverage matrix now reports a certified total source bound where available, separately from the SMT capacity.
