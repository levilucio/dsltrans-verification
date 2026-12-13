# What does “exactly one” refer to?

We proposed 14 requirements for four existing transformations. **11 held and 3 had replayed counterexamples.** All four transformations and their metamodels are unchanged. Each requirement was also exercised on a legal concrete input that matched its precondition. These are candidate expectations for review, not an external specification of intended behaviour.

The three failures reveal different ways in which the choice of what to count changes a requirement. The counts below come from the small concrete models in the [runner](../../scripts/run_absence.py). The prover can independently find other violating models.

## One schema for a package

A database designer might ask for “one schema per package”. Does a schema count if it is never attached to the database root?

| [Class2Relational](class2relational.dslt) | Result |
| --- | --- |
| Each package has exactly one schema linked to its model's database root. | HOLDS |
| A model never acquires the schema of a package outside its root packages. | HOLDS |
| A package containing an abstract class has at most one schema traced to it, including unattached schemas. | VIOLATED |

In the [transformation](../class2relational_concrete.dslt), `Package2Schema` creates a schema and links it to the database root. `AbstractClass2TableWithDiscriminator` creates another schema for the same package and links a table to it. The second rule has no backward lookup for the schema. One package and one abstract class therefore give **two schemas, one attached**. A model, a package and an abstract class suffice to reproduce the violation. If the intended design requires a single shared schema, review the second rule for reuse. Separate target well-formedness checking would also be useful here.

## One grant per delegation or per pair of roles

| [Organization2AccessControl](organization2accesscontrol.dslt) | Result |
| --- | --- |
| Each delegation between distinct roles in the same organization has exactly one correctly directed grant traced to that delegation. | HOLDS |
| A delegation never generates a grant in the reverse direction. | HOLDS via Z3 |
| A self-delegation issues no grant. | HOLDS |
| Two different roles have at most one grant in a given direction, even with multiple delegations. | VIOLATED |

The [rule](../organization2accesscontrol_concrete.dslt) creates a grant per delegation. Put two distinct delegations from role A to role B in one organization. Each gets **one** grant and the ordered role pair gets **two**. The first property counts grants traced to a particular delegation, linked to the correct principals. The last counts all grants between those principals. An audit log may require both records. A deduplicated authorization table might require one. These contracts concern the generated records, not enforcement by a running service.

## Two places and how many transitions?

| [SimplePDL2TINA](simplepdl2tina.dslt) | Result |
| --- | --- |
| Each work definition gives rise to exactly two places. | HOLDS |
| Each work definition has exactly one transition traced to it, even when sequenced. | VIOLATED |
| Each sequence between distinct work definitions contributes exactly two transitions. | HOLDS |
| Sequencing a work definition to itself creates no arc for that sequence. | HOLDS |

In the [transformation](../simplepdl2tina_concrete.dslt), `Work2Transition` creates one transition per work definition. For A followed by B, `Sequence2Arc` creates two more. DSLTrans traces each freshly created object to **every** matched source object. Consequently each of A and B has **three** traced transitions, even though only one transition was produced by its own work rule. A trace alone cannot express which work definition a transition is meant to execute.

## Access to courses

| [University2ITSystem](university2itsystem.dslt) | Result |
| --- | --- |
| A professor has no recorded staff access to a course unless they teach it. | HOLDS |
| A locally taught course with a locally enrolled student has at least two distinct grants linked to accounts on that course resource. | HOLDS |
| Each local enrollment has exactly one access record on that course resource linked to that student's account. | HOLDS |

The lower bound counts records. By itself it would also allow two grants to the same person. The last requirement fixes both identities through the account and course resource. It does not impose a direct trace on the record. The optimization must infer those origins from [the rules](../university2itsystem_concrete.dslt).

## Performance of the static analysis

We ran the same verifier with only the new source-fact and trace inference disabled or enabled. The [raw CSV](timings.csv) contains all 15 measurements for each configuration, proof reasons and concrete pre-match counts for the 14 new requirements. The table shows medians in milliseconds. Ratios use the unrounded medians.

| Requirement | Disabled | Enabled | Speedup |
| --- | ---: | ---: | ---: |
| No grant for a self-delegation | 22.07 | 0.26 | 86.4× |
| No arc for a self-sequence | 21.35 | 0.24 | 89.4× |
| No schema from an unrelated package | 26.58 | 1.34 | 19.8× |
| Staff access only for the instructor | 39.95 | 0.61 | 65.6× |
| No connector for a self-loop | 20.12 | 0.24 | 84.2× |
| No student access without enrollment | 37.72 | 0.65 | 58.2× |
| No local access without enrollment | 43.69 | 0.67 | 65.1× |
| No reverse grant, solver fallback | 30.74 | 31.42 | 0.98× |
| Exactly one grant for a local enrollment | 96.30 | 1.83 | 52.7× |
| Exactly one root-linked schema | 59.81 | 2.90 | 20.6× |
| Missing enrollment check, replayed violation | 46.84 | 47.13 | 0.99× |

Seven of eight true absence properties avoided the solver. Across those seven the median speedup was **65.6×**. In the matched local enrollment pair, proving absence took 0.67 ms and proving presence took 1.55 ms with the optimization enabled. The negative mutant and the reverse direction still require the solver. Small fluctuations in unaffected controls are visible in the raw data. These timings describe the selected cases on one machine.

### Why it works

The [Lean proof](../../../../lean/DSLTrans/Absence.lean) starts from a hypothetical complete post-match. In the enrollment case the account has a student origin and the resource has a course origin. Every possible emitter of the corresponding output edges must justify transferring those origins to the access record. For reused endpoints the static check requires a suitably typed backward key and at most one compatible origin at every possible creation site. A joint account traced to two students would invalidate that inference.

Every remaining producer of the access record must match the enrollment edge between those particular objects. The source condition excludes precisely that edge. The post-match is therefore impossible. A separate check handles two functional endpoints that coincide in the source but must be different in a producer's injective match. Inferred origins can also make the existing creation-site count bound applicable.

The [Python implementation](../../src/dsltrans/absence.py) uses a work list over the original rules. It never uses an unsuccessful inference to conclude that a violation exists. Inconclusive cases continue to the existing solver and full replay. For counted requirements with an explicit input guard, the prover also tries up to eight pre-match valuations for replaying concrete violations. This probe cannot prove a property. The Lean results concern normalized semantics. They do not certify the parser, Python translation, SMT implementation or timings.

### Reproduce

From the prover directory with dependencies installed, run

```bash
PYTHONPATH=src python scripts/run_absence.py --rounds 15 --out /tmp/absence.csv
PYTHONPATH=src python -m pytest -q tests
bash ../../lean/verify.sh
```

The four files here contain property blocks. Append each to the corresponding existing `*_concrete.dslt` file to inspect that specification in the editor. The runner does this in memory. It also checks four [earlier controls](../counting/README.md) and the mutant that ignores enrollment. Both modes agreed on all 19 cases, with 38 configurations and 570 timed verifier calls. One shuffled warm-up and 15 shuffled rounds used seed 20261213, a fresh verifier per call, one process, Python 3.12.16 and Z3 4.13.0 on a shared AMD EPYC 9V74 host. Timing includes verifier construction, proofs and any replay. Parsing, concrete controls, process startup and switching modes are excluded. Compare modes within this run. The previous benchmark used different hardware.
