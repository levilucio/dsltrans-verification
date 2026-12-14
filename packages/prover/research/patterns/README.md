# How expensive are composed transformation requirements?

**CDSE 0.2 · 17 requirements · 4 transformations · 24 distinct proof obligations**

The five obligations behind “Each place shall have its own OR state containing only its corresponding basic state” took **3.05 ms** together after optimization, compared with **70.85 ms** before. An extra hyperedge placed inside that OR state violates only the last obligation. Dropping this check to save time would lose exactly the protection provided by “only”.

## Results

Median milliseconds per verification in a warm Python process, 21 measured rounds per cell. The full comparison keeps the meaning and list of obligations fixed. The first-atom column is a weaker baseline. For P3 it checks only whether one OR state corresponds to a place.

| Requirement | First atom | Full before | Full with certificates | Speedup on same requirement |
|---|---:|---:|---:|---:|
| S2 · one exclusive resource place per resource | 0.573 | 18.762 | 0.813 | 23.1× |
| U1 · one exclusive account per student | 1.798 | 23.388 | 2.697 | 8.7× |
| U2 · exactly one local enrollment grant, zero otherwise | 2.486 | 48.094 | 4.544 | 10.6× |
| D1 · one exclusive deployed node per component | 0.879 | 22.059 | 1.360 | 16.2× |
| P3 · exclusive OR state containing just the corresponding basic state | 0.678 | 70.852 | 3.053 | 23.2× |
| D3 · two hops through the same relay, one joint pattern | 77.672 | 76.076 | 82.777 | 0.92× |

D3 has only one obligation and the positive certificate checks 76 source cases. It received no applicable shortcut. Its three columns time essentially the same operation. Timing differences on this control and the tail latencies caution against overinterpreting small changes. For P3 the optimized composition still costs about 4.5 times the much weaker first atom.

| Whole catalogue | Calls before → shared | Before | Certificates alone | Certificates and sharing |
|---|---:|---:|---:|---:|
| SimplePDL → TINA | 4 → 3 | 20.800 | 2.521 | 1.466 |
| University → IT System | 6 → 6 | 72.430 | 7.694 | 8.294 |
| Component → Deployment | 4 → 4 | 102.258 | 87.052 | 91.904 |
| Petri net → Statechart initialization | 14 → 11 | 163.092 | 49.170 | 49.263 |

The cost of P7 and P8, ruling out spurious incident edges, dominates the optimized Petri net suite. The compiler shares only identical contract records within one verification call, for one transformation and one configuration. It does not reuse timeouts or cache results across mutated transformations. The benefit in the natural catalogues is small after the new static checks.

The stress test repeats P1–P4 together 2, 5 and 10 times. At 40 entries, sharing reduced 100 calls to 7 and 60.340 ms to 4.593 ms. These are deliberate duplicates, an upper-end reuse scenario. It does not estimate the cost of 40 independent requirements or increasing input-model size.

Every complete composition held on the four original transformations under the verifier's supported semantics. Each generated contract also had an activating well-formed source fixture. All nine seeded faults produced replayed counterexamples before and after the change. Latency on faults varies, for example 24.16 → 25.37 ms for a spurious input connection and 88.42 → 62.16 ms for an extra child. Sound rejection, rather than uniform speedup on faulty programs, is the goal of the negative controls.

[Raw samples](results/timings.csv) · [Medians and p95](results/summary.csv) · [Proof reasons](results/proofs.csv) · [Replay witnesses](results/witnesses.json) · [Environment](results/environment.json)

## The controlled language

Use the [catalogue](requirements.tsv) as input and [group map](results/groups.json) to trace requirements to generated blocks. IDs start afresh within each transformation. The working grammar extends [the pilot](../pilot/Controlled-English-DSLTrans.md) with two typed phrases. Only dictionary-approved owner, child and containment combinations can expand the longer form.

| English construction | Compilation |
|---|---|
| Each ⟨source⟩ shall correspond to exactly one ⟨target⟩. | Count distinct target objects, existentially hiding auxiliary matches. |
| Each ⟨source⟩ shall have its own ⟨target⟩. | Count exactly one and forbid sharing between two distinct sources. |
| Each ⟨source⟩ shall have its own ⟨owner⟩ containing only its corresponding ⟨child⟩. | Require ownership, a unique child representative, the correct membership and the count of all contents. |
| For each … where …, if …, …, and none otherwise. | Keep the scope in all clauses. Conjoin the positive obligation with a prohibition per missing direct guard. |
| Preserve connections | Bind the common endpoints in one joint pattern. D3 reuses the relay in both hops. |
| No additional connections in scope | Forbid an output connection for each pair lacking the associated input connection. P5 with P7 and P6 with P8 cover the two directions of incidence. |

The last two rows are realized by the ordinary controlled clauses in the catalogue. They are semantic patterns, not additional English keywords. Unrestricted English prompts are reviewed separately. A sentence boundary closes all local bindings.

### Petri net case

[The transformation](../../examples/pn2sc_init_concrete.dslt) implements the structural initialization of Van Gorp and Rose, [TTC 2013 §2.2](https://arxiv.org/pdf/1312.0342). The first layer creates a basic state and its OR container per place and one hyperedge per transition. The second layer looks up OR and hyperedge representatives and emits directed next links. Their inverse is implicit. This adopts the OR representative reading of the incidence requirement. The source case assumes a single net. The structural checks use no global root count. Copying names, reduction, eventual top state, firing behaviour and preservation of markings are outside this model.

For P3 the [generated contracts](results/pn2sc_init.dslt) are CDSE2, CDSE3, CDSE1, CDSE4 and CDSE5. The first three make the required representatives unambiguous. CDSE4 proves membership for the correct basic state. CDSE5 drops the child's trace filter and counts every immediate State child, including a hyperedge. The broad child domain and ordinary acyclic containment are important. Injective graph matches do not see a malformed self-containment edge. The transformation creates fresh, distinct objects in this relation.

Tests independently execute all 16 incidence configurations on two places and one transition and compare the edges against the input relation. The symbolic checks use the transformation without imposing that fixture size. Scoped reverse coverage cannot rule out every unexplained object in an arbitrary target. The unrestricted global output quantifier remains open.

## Why the shortcuts are sound

1. **Non-sharing.** If every possible fresh producer has at most one match column compatible with the source type, a target cannot trace to two distinct sources of that type. All compatible subtypes and producers count. A joint creator invalidates this shortcut.
2. **Functional owner.** Suppose a course determines its offering department. For each eligible grant producer there must be a link from the same owner variable both to that course and to the student. The unique course owner must equal the department in the precondition. A missing membership contradicts the firing. If several departments may offer the course the argument fails.
3. **Single child.** Inspect every emitter of the association. Exactly one edge site with two fresh endpoints and a unary source match determines the child once the owner's source trace is fixed. A reused endpoint, another edge site, or another input variable disables this argument. No assumption of output conformance to a target upper bound is used.

The original verifier remains available whenever a certificate does not apply. Benchmark mode `before` disables the three additions while retaining previous inference. Modes `static` and `shared` enable all three. Every mode verifies all indicated clauses without short-circuiting. The benchmark randomizes jobs with a fixed seed, discards one warmup, and times verifier construction and verification after parsing. Each contract receives a 10 s budget. Timings are local observations, with no machine isolation or significance claims.

[Requirements.lean](../../../../lean/DSLTrans/Requirements.lean) proves that the interpreted pattern expands to equivalent obligations over supplied relations. It connects unique projected roots, absence and connected witnesses to the counting semantics, proves a unary child bound and establishes that deduplicating obligations preserves conjunction. [Absence.lean](../../../../lean/DSLTrans/Absence.lean) proves the other two shortcuts. These results concern the formal semantics. The parser, dictionary choice, Python implementation, SMT backend and unrestricted English interpretation are outside the verified boundary.

## Unrestricted English and ambiguity

[Four paired readings](results/readings.json) show why agreement with a correct transformation cannot select the intended semantics. Both readings hold on the original. Each faulty transformation still satisfies the weaker reading universally while producing a concrete counterexample to the stronger one.

| Prompt in domain language | Decision for an expert | Distinguishing change |
|---|---|---|
| Initialize each place with its basic state inside its own OR state. | Can the OR state contain another state too? | Add a hyperedge child. |
| Translate input arcs into connections between corresponding states. | Are additional connections allowed? | Connect a place and transition with no input arc. |
| Record a grant for each local enrollment. | Are grants for other pairs prohibited? | Ignore enrollment when creating grants. |
| Keep the connections along the route through the relay. | Must both hops use the same relay object? | Create a fresh destination at each hop. |

These readings were supplied manually. They test a review method and cannot establish a probability of correct English interpretation. The next independent test should elicit a free reading from a domain expert before showing that expert the two candidate outputs. The [earlier external corpus](../external/CDSE-External-Study.md) preserves the source locations.

## Run it

From `packages/prover` with Python 3.12 and the development dependencies installed, run the following commands. The checker prints per-requirement results and counterexamples. Use `--emit` to print only the generated property blocks.

~~~sh
python -m pip install -e '.[dev]'
export PYTHONPATH="$PWD/src:$PWD/scripts:$PWD/research"
python -m patterns.check pn2sc_init
python -m patterns.check pn2sc_init --sentence 'Each place shall have its own OR state containing only its corresponding basic state.' --emit
python -m patterns.experiment --rounds 21
python -m patterns.readings
python -m pytest -q
bash ../../lean/verify.sh
~~~

The last command needs the pinned Lean toolchain. The two experiment commands replace their respective tracked result snapshots. The checker evaluates conjunctions of universal contracts. A replayed violation refutes the conjunction. Every atom must be completely established for HOLDS. All remaining cases are UNKNOWN.
