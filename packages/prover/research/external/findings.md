# What does “exactly one” count?

**An external test of Controlled Domain-Specific English 0.1 for DSLTrans · 14 December 2026**

A Petri net place gives rise to a basic state inside an OR state. If the correct basic state is there, can anything else be there too? This small question separates three meanings of “one” that recur across published transformation specifications.

| Intended meaning | Count over | What can still go wrong |
|---|---|---|
| One representative per input | Objects related to a particular input | Two inputs share one representative |
| The container holds only that object | All immediate contents of the identified container | A count filtered by provenance misses an extra child |
| The whole output consists of the specified objects | All output objects in scope, including unexplained ones | An untraced object escapes every per-input count |

The first two problems have useful solutions in the frozen language. The third motivates a small extension for output scope. A separate problem concerns the trustworthiness of a trace as evidence of correspondence.

## 1. Evidence and limits

I extracted 29 obligations from six published sources. Five are model transformation examples or contest specifications. One is a W3C database-to-RDF mapping. Each entry below points to its source and gives my paraphrase. I split some conjunctions, for example creation and naming, and kept some contextual policies together. This is a deliberately varied sample. The authors supplied the specifications. I selected the clauses, made the interpretations, wrote the tests and assigned the judgments. Independent human agreement remains unmeasured.

| Published case | Direct | Weaker | Open |
|---|---:|---:|---:|
| Families → Persons | 3 | 0 | 1 |
| Petri nets → Statecharts | 4 | 1 | 2 |
| SimplePDL → Petri nets | 1 | 2 | 1 |
| Graph updates and migration | 0 | 2 | 2 |
| Java → State machine | 0 | 0 | 5 |
| Relational database → RDF | 0 | 2 | 3 |
| **Total** | **8** | **7** | **14** |

**Direct** means I found a reading for the selected obligation under the stated assumptions. **Weaker** means the reading retains an identifiable necessary condition and loses something material. **Open** means I did not find a defensible translation for the central requirement in the frozen fragment. These are review judgments. No label establishes equivalence to unrestricted English or impossibility of a different encoding.

The 15 attempted readings use 23 sentences. Each compiled to one DSLTrans contract. All passed parsing and structural type checks. Two existing repository transformations support nine of those checks. For the other 14 I supplied reduced typed schemas and evaluated selected input–output pairs. Five Java obligations remain open. No precomputed descendant flags, extracted activation nodes or output-correctness predicates were added to the dictionaries.

The pilot’s 26 out of 32 used hand-designed examples and included qualified readings. Different clause boundaries, domain mix and acceptance criteria make a percentage comparison misleading. The SimplePDL domain also overlaps the development set. The test freezes the compiler and grammar and allows domain vocabulary to vary. It does not evaluate automatic understanding of free prose.

## 2. Petri nets as a decisive test

Van Gorp and Rose specify an injective place-to-OR mapping and singleton contents during **initialization** (§2.2). Later reductions can change the contents. Applying this invariant to the final statechart would check the wrong stage.

Let B(p) and O(p) denote the unique traced basic state and OR representative for a place p. Assume each place belongs to the single net, these traces mean the intended correspondences, containment is acyclic, and the declared State type covers every possible child. The first three obligations in the catalogue compile to five sentences. The two most informative ones are the following.

> For each net N and place P where N includes P, the chart shall contain exactly one basic state B for P such that an OR state O for P contains B.

> For each net N and place P where N includes P, the chart shall contain exactly one state S such that an OR state O for P contains S.

The first establishes membership of B(p). The second counts all children of O(p). In the second sentence the deliberate omission of **for P** after S is essential. Together with the uniqueness assumptions, membership and size one imply that the contents are exactly {B(p)}. Conversely that singleton satisfies both counts. This argument concerns the specified snapshot and correspondence interpretation.

The two sentences may use the same representative across their separate matches because P2 establishes uniqueness. Without that premise, a shared spelling of O across sentences provides no such guarantee.

### Finite checks against separate predicates

I evaluated generated contracts with the repository’s concrete checker and compared them with predicates written directly over sets, endpoints and values. The test objects are local projections. Some intentionally describe faulty outputs. The table counts configurations, never independent English requirements.

| Question | Configurations | Incorrect acceptances before | After |
|---|---:|---:|---:|
| P2 · Relation between two places and two OR states | 16 | 2 with exactly one per place | 0 after prohibiting sharing |
| P3 · Subsets of three potential children | 8 | 3 with just the correct-child test | 0 after counting all children |
| G1 · Two labelled edges on two nodes, fixed identities | 256 | 84 with only the distinct-endpoint clause | 0 after adding the loop clause |

There were no incorrect rejections in these three comparisons. For P3 the three possible children are the intended basic state, another basic state and a hyperedge in the simplified State hierarchy. The enumerations are exhaustive within those bounds. They are not unrestricted proofs.

## 3. Counterexamples to plausible English readings

**Exactly four places.** The published SimplePDL mapping distinguishes four lifecycle roles and introduces five further places for timing. In a five-case comparison, exactly four traced places accepted a duplicated lifecycle role with one missing role. It also rejected an activity with all four correct roles and five clock places. This candidate is **incomparable** to the four-role obligation. The weaker lower bound retained in S2 accepted two incorrect cases. No count on generic places can distinguish the projections ABCD and ABCC when the role information is erased. Letters denote lifecycle roles and digits denote clock places in the data.

**Exactly one statechart.** P6 accepted a single traced chart alongside one or two untraced charts. A trace-filtered count and a global count agree only if all output charts are covered by the correspondence.

**Reverse every edge.** Even after the loop repair, all 16 correctly reversed graphs augmented with one unexplained edge passed G1. The source specifies an update. I interpret it as changing only the direction of existing edges. If additions are allowed, this particular disagreement disappears. For G4 a three-edge chain with a spurious length-three shortcut passed. So did a two-node cycle missing both required loops under the relation-square reading.

**Omit NULL values.** R2 distinguished absence from presence in all eight cell cases, yet accepted one triple carrying 8 for a source value of 7. The structural projection erases the difference between the two literal values. The W3C mapping also specifies subject and predicate construction. Explicit absence alone cannot discharge those obligations.

**No send call.** The Java case requires searching an enclosing block and assigning a default action if there is no relevant call. A missing direct link between already bound objects differs from the absence of any matching call. The fallback still produces an action value. Translating this as “and none otherwise” changes the requirement.

## 4. What the existing prover actually established

I used [dsltrans-verification at 5e7ae3a](https://github.com/levilucio/dsltrans-verification/tree/5e7ae3ac79131370857f0e4ca246ae114f9d367f/packages/prover/examples). These are related variants. The results make no claim about the original ATL implementations.

| Repository variant | Outcome | Explanation |
|---|---|---|
| SimplePDL S1 | HOLDS | Exactly one traced net per process |
| SimplePDL S2 | VIOLATED | The fragment creates two places for an ordinary work definition. The external lower bound is four. |
| SimplePDL S4 | VIOLATED | A self-dependency is allowed by the fragment’s source shape. The rule binds distinct predecessor and successor variables, so no arc is created. The ordinary two-activity fixture passes. |
| Persons F1–F3 | 6 UNKNOWN | The unrestricted roleTag string blocks finite-domain verification. All six pass with an ordinary family in concrete execution. |

The Persons variant also permits an unattached member or one member linked as both father and son. The first gets zero people and the second gets two. These are concrete failures of F1 in that variant. They are not evidence of errors in the external exercise, which has different membership assumptions. Similarly, a source restriction forbidding self-dependencies would remove the displayed S4 counterexample.

## 5. Design recommendation

1. **Fix the comma ambiguity in the parser separately.** The frozen implementation rejects the unguarded single-role prefix “For each place P, the chart …”. Its role list consumes the comma. The study retains a regression probe and instead names the unique containing net in P3. That rewrite depends on the ownership assumption.
2. **Add controlled phrases for identity and scope first.** “Each place has its own OR state” can expand to totality, uniqueness and non-sharing. “It contains only the corresponding basic state” can expand to membership plus a count of all contents once the owner is unique. Require authors to choose whether counts include objects without a trace.
3. **Investigate output-wide coverage as a separate formal extension.** “Every output X is justified by some source pattern” needs the reverse direction of quantification. Define whether evidence is a trace, a structural match or a value-based key. Separately support global counts. These are proposed capabilities.
4. **Next test the role of values and paths.** Start with equality, constants and copying. Treat concatenation, recursive navigation and negated existential guards as distinct extensions. A missing field in the metamodel cannot be recovered by English syntax.
5. **Obtain independent readings before estimating fidelity.** The companion review page exposes each source and paraphrase before the proposed translation. Two reviewers can write their own readings, inspect candidate contracts, and record a distinguishing example. Compare judgments before adjudication, especially where a source permits more than one interpretation.

## 6. Source-by-source catalogue

The wording in each entry is a study paraphrase. Original locations are given for comparison. Sentences within an entry are conjoined. The letters identify the corresponding rows in the machine-readable results.
