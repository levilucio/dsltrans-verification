# A checked cutoff theorem for DSLTrans

This Lean 4 project accompanies the [proposed mathematical correction](../packages/prover/docs/cutoff-repair.pdf) at revision `9d7e5b2`. It formalizes the positive structural fragment and an extension for counting and absence with local values, injective source and post matches, and unique backward resolution. The proofs cover the source cutoff, the static stability analysis, and semantic reductions used in the prover. They concern the definitions in this folder. Translation of a particular DSLTrans file, Python execution and generation of Z3 constraints remain separate verification problems.

## Reproduce

Use the toolchain pinned in [lean-toolchain](lean-toolchain). The project uses Lean and its standard library with no third-party packages. With Lean 4.19.0 available, run from the repository root.

```bash
bash lean/verify.sh
```

For a clean build and individual inspections, run from this directory.

```bash
lake clean
lake build
lake env lean Audit.lean
lake env lean Demo.lean
```

[Audit.lean](Audit.lean) inspects the transitive axiom dependencies of every loaded theorem in the DSLTrans namespace, including generated lemmas. It fails on dependencies outside `propext`, `Quot.sound` and `Classical.choice`, including `sorryAx`. It prints the dependencies of selected results. [Demo.lean](Demo.lean) evaluates the executable checks and prints the types of key theorems. Its first five outputs are 12, 17, none, some 2, none.

## What went wrong

In [Counterexample.lean](DSLTrans/Counterexample.lean), every A creates one Xᵢ. Each B tagged i causes an extra Xᵢ to be traced to that A. A reader creates Y only when its Xᵢ lookup has a unique result. An A loses every Y precisely when every tag is present.

- `Example.unique_iff_missing` derives the lookup behavior from the execution semantics.
- `Example.exact_minimum` proves that the least violating input size is n + 1 for every n. The lower bound counts distinct tags and a separate A. The upper bound constructs the graph.
- `Example.finite_twelve_fails` restricts the 16 tags to the finite domain 0 through 15. Every legal input up to 12 objects passes. The legal 17-object input fails. The historical parameters (2, 2, 1, 1, 1) are supplied explicitly in `twelve_fails`. Lean does not infer them from the Python implementation.
- `Example.layer_deletion_fails` moves the extra creators into a separate middle layer and proves that deleting it makes the property universally true. A proof on an arbitrary layer subset cannot be lifted.
- `Example.reject_bad` checks the repaired refusal to issue a global cutoff. `Checks.local_despite_ambiguity` still proves the different requirement that every A has a traced X₀, using only the stable projection.

## Level 1 — restricted cutoff

Read [Graph.lean](DSLTrans/Graph.lean) and [Semantics.lean](DSLTrans/Semantics.lean) for the definitions. Inputs have finite live vertex lists. A relation is observed only at live endpoints. A schema supplies concrete types, local value domains, typing, lower and upper multiplicities, functional ends and containment. A height function witnesses acyclicity of containment. Each demand specifies its direction and its eligible concrete neighbour classes. Include all applicable inherited and reverse demands in the schema.

Programs list **the latest layer first**. Each layer sees only the output of the strict past. Creation sites identify fresh apply variables. Each fresh object records the ordered tuple of all matched source IDs, its exact class and an immutable payload. A backward key intersects the required traces, type test and compatibility test, then requires exactly one candidate. A rule contributes facts only after every lookup succeeds. A postcondition requires one injective witness of the whole graph for each pre-match.

[Closure.lean](DSLTrans/Closure.lean) checks a supplied depth on every mandatory dependency reachable from the pre-pattern. At depth zero only an empty class list succeeds. A zero lower bound requires no recursion. For a successful depth, the recurrence counts one root plus each positive demand multiplied by the largest subtree cost among its possible concrete neighbour classes. The cutoff sums those maxima over all pre-vertices. The depth is a certificate of termination, independent of the old sizing heuristic.

[Cutoff.lean](DSLTrans/Cutoff.lean) proves `cutoff_correct`. If `certifiedBound s t p depth = some n`, then for any postcondition q the following are equivalent.

1. Every legal source satisfies the contract.
2. Every legal source with at most n total objects satisfies the contract.

`small_violation` retains the particular bad pre-match. The proof selects actual neighbours from the violating input, permits sharing, restricts the graph, and transports any hypothetical post-witness back to the original. The bound is on the source only. [Composition.lean](DSLTrans/Composition.lean) also proves `normalized_sources`, which permits canonical live IDs at each size. A finite enumeration additionally needs finite observable data and relation vocabularies. The proof of the size bound itself allows arbitrary natural-number payloads.

## Level 2 — static checks and optimizations

| Module | Key result | What Lean checks |
| --- | --- | --- |
| [Keys](DSLTrans/Keys.lean) | `candidate_site`, `determined_unique` | Each real candidate is covered by the static producer list. Unambiguous trace origins and functional links in either direction fix the entire producer tuple. |
| [Projection](DSLTrans/Projection.lean) | `lookup_preserved`, `projection`, `checked_stable` | The single-site test and the fixed unary alternatives test preserve every successful lookup needed by the projection. All earlier sites count, including omitted ones. Stability follows from a Boolean check. |
| [Copy](DSLTrans/Copy.lean) | `repeat_neutral` | A repeated field comparison is redundant when every compatible creation site initialized it from the same uniquely keyed source field. The creator equation is an explicit premise. |
| [Certificates](DSLTrans/Certificates.lean) | `missing`, `proof_sound`, `all_seeds` | An early positive witness persists. Closing a missing lower bound requires covering both aliases and fresh objects. Each infeasible branch must justify why no legal extension exists. |
| [Renaming](DSLTrans/Renaming.lean) | `Perm.execution`, `Perm.bad` | A simultaneous permutation of the whole source and its match transports the entire execution, even when lookup uniqueness matters. |
| [Symmetry](DSLTrans/Symmetry.lean) | `Perm.align`, `typed_symmetry`, `canonical_bound` | Two same-type injections extend to a type-preserving permutation. One representative per orbit suffices in existential search over worlds. Every match still matters on a fixed input. |
| [Slots](DSLTrans/Slots.lean) | `ticket_inj`, `dedicated`, `slot_equiv`, `mixed_equiv` | Distinct site IDs and binding tuples give faithful live slots. Decoding the slots preserves joint witnesses. Classes with insufficient capacity retain a faithful original allocation. |
| [Capacity](DSLTrans/Capacity.lean) | `rows_length`, `counted_cover`, `capacity_equiv` | The product of decreasing available counts equals the candidate enumeration length. Overlapping domains can overcount. The per-class comparison safely chooses between strategies. |
| [Sparse](DSLTrans/Sparse.lean) | `prune_reuse`, `prune_post`, `sparse_exact`, `trace_exact` | Filtering on necessary support preserves candidates. An actual firing must justify each edge and trace. Lazy validation also needs the producer-to-fact inclusion. |
| [Factoring](DSLTrans/Factoring.lean) | `split_exact`, `factor_independent` | Structural blocks must retain cross-block disequalities. Disjoint concrete types permit independent existential checks. |
| [Composition](DSLTrans/Composition.lean) | `optimized_cutoff`, `evidence_sound` | The cutoff composes with canonical source matches and dedicated slot allocation. A positive proof tree or a replayed violation gives a conclusive answer. |

[Checks.lean](DSLTrans/Checks.lean) gives a worked two-layer example. Each source A has a mandatory functional link to B. The first layer creates an X from the pair and the second resolves it by A alone. Lean proves the universal traced-Y property, checks a real two-object input, computes a cutoff of two, and rejects the same producer when functionality is removed. Further regressions cover ambiguous unary alternatives, cycles, duplicate site IDs, shared post types and multiple required neighbours.

## Counting and absence

Start with `Counting.Example.old_bound_fails` at the end of [Counting.lean](DSLTrans/Counting.lean). One rule creates a target for each A and another creates one for each pair (A, B). The one-object bound suffices for existence. The first duplicate appears on two objects. The checked upper bound is five, which illustrates why using the bound as a memory allocation would be wasteful.

Next read `AtLeast`. For one fixed input match, each distinct value of the selected target variable must have a complete post-match. The auxiliary objects can coincide across matches. A `Context` supplies an input condition preserved by restriction, for example `noExtension`. The two proof directions use different arguments.

- `lower_cutoff` retains the input match and its mandatory neighbours, of cost K. If the smaller run supplies k distinct objects, stability lifts them to the original run.
- `absence_cutoff` retains a forbidden witness as well. Each selected object and link may require retaining a producer and recursively retaining successful earlier reads. The cost S of one witness is the number of post variables plus links, multiplied by the per-fact budget. The bound is K + S.
- `upper_cutoff` and `exact_cutoff` use K + (k + 1) S. This retains enough facts for k + 1 distinct values. The proof assumes the checked stability condition and finite mandatory closure for the pre-match and producer patterns. The positive half needs closure only for the pre-match.

[CountKeys.lean](DSLTrans/CountKeys.lean) gives a separate sufficient condition. If trace origins and functional links fix every variable of each eligible producer, each creation site contributes at most one possible object per input match. Read `root_candidate` and then `site_bound`. The latter requires a valid source, a pre-match and a successful `capOK` check. It needs no enumeration through the cutoff.

See the [executable examples and measurements](../packages/prover/examples/counting/README.md). The Lean theorems do not verify the Python implementation of these checks or the production-event SMT query.

## Inferring absence from producers

Start with `Enrollment.only_enrolled` at the bottom of [Absence.lean](DSLTrans/Absence.lean). This is a reduced example. Read the goal first, then inspect the proofs named `student` and `course`. The postcondition names only the origins of the account and the resource. The two applications of `Trace.along` recover both origins of the grant in opposite edge directions.

- `single_origin` and `trace_sound` justify crossing an emitted edge. A backward key of the right type alone is insufficient if the reused object could have two origins of that type. All emitters of the relation must pass the check.
- `exclude` reduces a hypothetical post-match to one of the eligible creators of a chosen object. `forbidden` shows that all such creators require an excluded source edge. `loop` uses functionality and injectivity to rule out coincident endpoints.
- `inferred_bound` lifts an entire family of distinct witnesses to a postcondition strengthened with justified traces. This permits applying `Counting.site_bound` to an object whose origins were implicit in its links.

These local deductions concern facts of actual executions. They need no global cutoff or stability hypothesis. The [requirements and benchmark](../packages/prover/examples/absence/README.md) exercise the corresponding Python checks.

## Controlled English after interpretation

Begin with `Phrase`, `meaning`, `compile` and `compileCorrect` in [Requirements.lean](DSLTrans/Requirements.lean). The input index ranges over the relevant source matches. A non-sharing condition uses distinct source objects. Read `only` to see why the final count in the [Petri net example](../packages/prover/research/patterns/README.md) must range over all children. The predicates are supplied by a reviewed interpretation of the dictionary.

`exactlyOne`, `connected` and `absent` connect predicates over projected target objects to the existing match and counting semantics. `sharing` removes repeated logical obligations. `singleChild`, `Absence.noSharing` and `Absence.ownerExclusion` establish the sufficient conditions used to avoid solver calls. The proofs do not check the Python parser or prove that the interpretation chosen by an author captures the meaning of free prose.

## Scope of the result

- This is a normalized mathematical semantics. Supply well-scoped variables and references, globally unique creation-site IDs, declared subclass expansions and total local data expressions. Use a single natural number to encode a record of attributes. Guards and payload functions receive data in declaration order. They cannot inspect object IDs. The dedicated-slot theorems explicitly check site numbering.
- Graph inclusions use shared names with agreeing type and value functions. The renaming results justify transporting names. Source legality has no arbitrary global constraints. The theorem covers direct positive matches with immutable observations. Ordered selection, mutable writes and arbitrary nested negation are outside the fragment.
- `none` from the static bound check means no certificate at the supplied depth. A larger depth may help. Stable partial proofs and replayed violations can succeed without a bound. No claim asserts that a failed stability check rules out every possible cutoff.
- The certificate rules require all relevant seed valuations and both kinds of completion. These are proof obligations. The proofs do not establish that a specific Python enumeration, finite budget, abstraction, parser, inheritance flattener, SMT encoding or solver run meets them. The program and proof checker in this directory share the same Lean semantics. The next verification boundary is translating actual specifications and checking their evidence against that semantics.
