# What does uniqueness cost?

The [follow-up experiment](../absence/README.md) adds static inference for absence and implicit trace keys. The measurements below describe the earlier implementation.

For 22 successful requirements across deployment and university administration, changing **at least one** to **exactly one** added a median **9.5%** per paired property. The median paired difference was **0.17 ms**. All 22 allowed the prover to bound the number of qualifying objects from their traces. With that check disabled, the same uniqueness proofs took a median **12.1 times** as long.

Absence can cost much more. In the matched course example, proving a recorded grant for an enrolled student took **1.90 ms**. Proving no such grant for an unenrolled student took **39.53 ms**. This 20.8× ratio describes one pair of requirements with different proof strategies.

[Raw timings and evidence](timings.csv) · [Deployment](component2deployment.dslt) · [University](university2itsystem.dslt) · [Runner](../../scripts/run_counting.py) · [Lean](../../../../lean/README.md#counting-and-absence)

## Expressing a requirement

Every student shall receive exactly one student account.

```text
property OneAccount {
    precondition { any s : Student }
    postcondition exactly 1 account {
        account : StudentAccount
        account <--trace-- s
    }
}
```

For each injective input match, count distinct objects assigned to the named **root** by complete output matches. A single account with several matching grants counts once. Two accounts can share an auxiliary object across their separate matches. Use `atleast k x`, `atmost k x` or `exactly k x` with k a nonnegative integer. The original plain postcondition still requires a joint witness. With a declared root, `atleast 1` is logically equivalent.

A student shall have no recorded access to a course unless enrolled.

```text
property OnlyEnrolled {
    precondition {
        any s : Student
        any c : Course
    }
    without { direct excluded : enrolled -- s.c }
    postcondition absent {
        account : StudentAccount
        resource : Resource
        grant : AccessRecord
        log : accessLogs -- resource.grant
        to : grantedTo -- grant.account
        account <--trace-- s
        resource <--trace-- c
    }
}
```

Each direct link listed in `without` must be missing between its already bound endpoints. `absent` forbids the entire joint output pattern. In this example the record need not itself carry a student trace. The links to the traced account and course resource suffice. This property alone permits a system with no grants. Combine it with a positive requirement for enrolled students. The checks concern the generated records and say nothing about enforcement by a running service.

## Coverage and cost

The [original experiment](../requirements/README.md) contains 24 hand-formalized requirements. Each strengthened property selects one target role, listed in the CSV. For instance D12 requires exactly one connector for the last dependency participating in the full 16-node output configuration. This does not imply that every other connector is unique or that no malformed extra connector exists. The independent `NoDuplicate` contract counts all connectors traced to any dependency, even those outside the prescribed route.

We also added a self-loop prohibition, a per-student account count, the general enrollment exclusion and a matched local enrollment pair. `LocalGrant` and `LocalExclusion` use the same four input roles and three output roles. The enrollment link changes from required to forbidden and the postcondition from existence to absence.

Of the 24 strengthened requirements, 22 hold. **D10Loopback** and **U09Visiting** were already violated by missing outputs. Both upper bounds still hold, which illustrates why at most one cannot stand in for exactly one. We excluded them from the aggregate successful-proof comparison. All 24 given concrete inputs triggered their preconditions.

| Successful checks on the same 22 graphs | Median time (ms) | Range (ms) | Sum of case medians (ms) |
| --- | ---: | ---: | ---: |
| At least one | 2.35 | 1.02–6.52 | 56.59 |
| At most one | 0.53 | 0.29–1.36 | 14.26 |
| Exactly one | 2.60 | 0.96–7.96 | 63.35 |
| Exactly one with the trace bound disabled | 33.54 | 23.24–41.06 | 722.89 |

The summed medians increased **11.9%**. The 9.5% figure above is the median of the 22 individual ratios, computed before rounding. Both compare the same implementation and graph. The `legacy` rows separately time the original plain existential path on the six cases eligible for its five-variable proof profile. Five successes had a median of 26.81 ms. That path also runs a candidate search. Its timings would conflate the change of proof strategy with the cost of counting.

| Requirement | Prove (ms) | Find and replay a violation (ms) |
| --- | ---: | ---: |
| D01 relay, exact connector count | 1.79 | 3.35 with duplicate connectors |
| D12 two stages, exact connector count | 7.96 | 19.67 with duplicate connectors |
| No duplicate for any dependency | 0.29 | 30.97 with duplicate connectors |
| No connector on a self-loop | 19.23 | — |
| Only enrolled students have recorded grants | 38.77 | 48.70 with the enrollment test removed |

The designated probes detected **8 of 8** seeded faults, up from **6 of 8** for the positive suite. The two gains were duplicate connectors and access without enrollment. Ten mutation rows include three probes for the same duplication fault. The other six changes were reversed endpoints, a split relay, missing containment, missing ownership and missing instructor or student access. These counts measure the chosen faults and requirements. They cannot estimate coverage of an arbitrary natural-language specification.

## Stressing the count threshold

| k | Prove exactly k replicas (ms) | Refute at most k pair outputs (ms) | Objects in replayed input |
| ---: | ---: | ---: | ---: |
| 1 | 0.35 | 18.63 | 3 |
| 2 | 0.34 | 20.19 | 4 |
| 4 | 0.41 | 24.36 | 6 |
| 8 | 0.58 | 27.15 | 10 |
| 16 | 1.04 | 42.35 | 18 |
| 32 | 1.74 | 65.56 | 34 |

Replicas use k independent rules keyed by one A, so the transformation grows with k. The second experiment keeps one rule producing an X for each pair (A, B), and counts X objects traced to a fixed A. The trace leaves B free. A violation needs one A and k + 1 distinct B objects. The two columns measure different tasks. Neither establishes asymptotic complexity.

## Why the costs differ

1. A lower bound uses the stable projection and concrete checks on input matches and any necessary completions. Larger connected patterns use adjacency indexes to enumerate injective bindings. The tests compare the results with declaration-order enumeration on all 24 input fixtures.
2. For an upper bound the prover first checks whether the required traces and functional associations fix the whole source tuple at each eligible creation site. Each such site contributes at most one distinct root. The test ignores other output conditions, so it can safely overestimate. When several sites could produce duplicates, one legal input may already demonstrate the violation.
3. Otherwise Z3 searches for necessary production events for k + 1 distinct roots, or one complete forbidden pattern for absence. A root-only check can rule out duplicates before considering auxiliary matches. The full query models required links, types, trace origins and creation keys. It can omit guards and backward lookup obligations. UNSAT rules out a violation under this encoding. SAT supplies a candidate input. Only a valid input replayed through the full transformation can establish a violation.
4. The reported cutoff is a sufficient **total source size** under the checked conditions. It is not allocated as a world of that size. D12 has bounds 63 for existence and 2,225 for uniqueness. Its successful proof needed no SMT enumeration. Bounds can be unavailable even when an independent certificate succeeds.

The [Lean proofs](../../../../lean/DSLTrans/Counting.lean) cover bounded support for counts and absence under the stated assumptions. [CountKeys](../../../../lean/DSLTrans/CountKeys.lean) proves the creation-site bound. Translation, the Python checker, the SMT encoding and the solver remain outside those proofs. This implementation can return UNKNOWN. An inconclusive projection, a non-replaying candidate, unsupported features or exhausted budgets do not establish a verdict. The extended path defaults to 32 variables per pattern. The SMT fallback limits witness copies to 64 and production events to 12,000. The solver timeout is not a hard wall-clock limit on Python work.

## Reproduce

From the prover directory with the project dependencies installed, run

```bash
PYTHONPATH=src python scripts/run_counting.py --rounds 11 --out /tmp/counting.csv
PYTHONPATH=src python -m pytest -q tests
bash ../../lean/verify.sh
```

Use `--write --rounds 0` to regenerate the two specification files. Without `--write` the runner checks that they match the generator. It rejects any unexpected verdict, incomplete result or inconsistent evidence. The run used Python 3.12.16 and Z3 4.13.0 on a shared AMD EPYC 7763 host. One warm-up and 11 timed rounds used shuffled order with seed 20261213, a fresh verifier per case and one process. The timer includes verifier construction, evidence checks and any replay. It excludes parsing, fixture construction, independent concrete controls and process startup. All 130 configurations were conclusive, with 107 HOLDS and 23 VIOLATED. Sub-millisecond differences can be noisy. Compare repeated runs on the intended deployment hardware before extrapolating.
