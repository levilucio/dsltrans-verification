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

### F · [Families → Persons](https://eclipse.dev/atl/documentation/old/ATLUseCase_Families2Persons.pdf)

Freddy Allilaire and Frédéric Jouault, ATLAS, 2007. The mapping on slides 24–25 uses each member as the unit of creation. The repository has different type names and input constraints.

**F1 · Direct** — slide 25, rule 1 and slide 24

Create a person for every family member.

> Each member shall correspond to exactly one person.

> For each member A and another member B, the directory shall contain no person P for A such that P also represents B.

Read the matched rules as one fresh person per member. The second sentence prevents two distinct members sharing a person. This is a local creation obligation, with no global closure claim.

**F2 · Direct** — slide 25, rule 2

A mother or daughter gives rise to a female person.

> For each family F and member M where F has mother M, the directory shall contain at least one woman W for M.

> For each family F and member M where F has daughter M, the directory shall contain at least one woman W for M.

Two universal implications distribute over the disjunction in the premise. F1 supplies uniqueness. This says nothing about the order of the people.

**F3 · Direct** — slide 25, rule 3

A father or son gives rise to a male person.

> For each family F and member M where F has father M, the directory shall contain at least one man W for M.

> For each family F and member M where F has son M, the directory shall contain at least one man W for M.

As in F2. Use the family links, without relying on the extra role attribute in the repository.

**F4 · Open** — slide 25, rule 4

Build the full name from the given name, a space and the family surname.

Requires a string expression and output equality. The repository variant also omits these name fields.

### P · [Petri nets → Statecharts](https://arxiv.org/pdf/1312.0342)

Pieter Van Gorp and Louis M. Rose, TTC 2013, EPTCS 135, 16–31. The equation “o.contains = {b}” in §2.2 refers to initialization. Section 2.4 describes the final result after reduction.

**P1 · Direct** — §2.2, place bullet

At initialization create a basic state for each place.

> Each place shall correspond to exactly one basic state.

Count the basic state per place. The naming part is recorded under P5. With ordinary containment, P2 and P3 also preclude sharing a basic state.

**P2 · Direct** — §2.2, equivalence paragraph

Each place has one OR representative and distinct places have distinct representatives.

> Each place shall correspond to exactly one OR state.

> For each place P and another place Q, the chart shall contain no OR state O for P such that O also represents Q.

Functionality and totality come from exactly one. Injectivity needs a second prohibition. Check the initialization snapshot.

**P3 · Direct** — §2.2, singleton equation

Initially the OR representative contains the associated basic state and nothing else.

> For each net N and place P where N includes P, the chart shall contain exactly one basic state B for P such that an OR state O for P contains B.

> For each net N and place P where N includes P, the chart shall contain exactly one state S such that an OR state O for P contains S.

Conjoin with P1 and P2. First bind the correct child. Then count every child, including untraced states of other kinds. The model assumes acyclic containment and State covers the whole child domain.

**P4 · Direct** — §2.2, transition bullet

At initialization create a hyperedge for each transition.

> Each transition shall correspond to exactly one hyperedge.

Local structural count. Naming is separate in P5. The count alone makes no claim about sharing between transitions.

**P5 · Open** — §2.2, two name equations

Give basic states and hyperedges the names of their respective places and transitions.

Cross-model attribute equality is unavailable, even when both names exist.

**P6 · Weaker** — §2.4, first sentence

The final output has exactly one statechart.

> Each net shall correspond to exactly one statechart.

Even with the case assumption of a unique input net and the intended trace to its chart, an additional untraced chart is invisible. This is a final snapshot.

**P7 · Open** — §2.4, reduction and residual net

Keep reducing until neither rule can run, including for nets outside the reducible class.

A maximal sequence and the updated input need operational semantics or an additional certified residual model.

### S · [SimplePDL → Petri nets](https://eclipse.dev/atl/usecases/simplepdl2tina/)

Benoit Combemale, Eclipse ATL, 2007. The translation schema separates four lifecycle places from a local clock with five places. The repository implements a simplified fragment.

**S1 · Direct** — Translation schema, process rule

Build the associated net for the process.

> Each process shall correspond to exactly one net.

One net per process under the single-process reading. This only counts the associated net.

**S2 · Weaker** — Translation schema, figures 3–4

Give each activity four distinct places recording the four lifecycle conditions.

> Each work definition shall correspond to at least 4 places.

Counting at least four general places is necessary under a direct activity trace. It says nothing about which conditions they denote. Counting exactly four places could reject the timed extension.

**S3 · Open** — Translation schema, local clock

Add five places for the local clock of a timed work definition.

The repository fragment exposes neither timed activities nor clock roles. A bound on all places would count unrelated lifecycle places.

**S4 · Weaker** — Translation schema, sequence rule

Connect the appropriate predecessor place and successor transition with a read arc for each dependency.

> Each sequence shall correspond to at least one arc.

A traced arc is necessary under a direct sequence trace. The fragment has no arc kind, incidence or sequence type. A normal arc would also pass this test.

### G · [Graph updates and migration](https://arxiv.org/pdf/1111.4739)

Steffen Mazanek, Hello World! An Instructive Case, TTC 2011, EPTCS 74, 22–26. Sections 2.3, 2.4 and 2.6 are separate tasks. Before and after graphs are compared through element identity in the update tasks.

**G1 · Weaker** — §2.3, reverse edges

Reverse every edge in place, including loops.

> For each edge E and node A where E starts at A and E ends at A, the graph shall contain exactly one arc X for E such that X starts at a vertex V for A and X ends at V.

> For each edge E, node A and another node B where E starts at A and E ends at B, the graph shall contain exactly one arc X for E such that X starts at a vertex V for B and X ends at another vertex W for A.

Compare snapshots via identity traces. The sentences check the endpoints of every original edge, even loops. They cannot exclude a newly inserted untraced edge under a pure-update reading.

**G2 · Open** — §2.4, node migration

Use a node’s former name as its new text.

Requires cross-model attribute equality.

**G3 · Open** — §2.4, edge migration

Set every migrated edge’s text to the empty string.

Requires a target literal constraint. A blank string is a value, distinct from absence of a match.

**G4 · Weaker** — §2.6, optional transitive insertion

The resulting adjacency relation is the original relation union its square.

> For each edge E, node A and another node B where E starts at A and E ends at B, the graph shall contain at least one arc X such that X starts at a vertex V for A and X ends at another vertex W for B.

> For each edge E, another edge F, node A, another node B and another node C where E starts at A and E ends at B and F starts at B and F ends at C, the graph shall contain at least one arc X such that X starts at a vertex V for A and X ends at another vertex W for C.

Check preservation and a necessary two-hop consequence for distinct nodes. This misses repeated-node walks and permits longer shortcuts. The specification is one step, not transitive closure.

### J · [Java → State machine](https://arxiv.org/pdf/1111.4738)

Tassilo Horn, Program Understanding, TTC 2011, EPTCS 74, 17–21. Section 2 describes code conventions for extraction. Inputs are Java syntax models. An already extracted call graph would change the problem.

**J1 · Open** — §2, core convention 1

Extract states from concrete descendants of State at any inheritance depth.

Direct subclass tests miss grandchildren. A precomputed descendant relation would move part of the task outside the grammar.

**J2 · Open** — §2, core convention 2

Recognize each singleton activation as a transition, however deeply nested in a method.

Needs unbounded containment navigation and recognition of the call chain. No preclassified activation nodes were added.

**J3 · Open** — §2, core naming

Use the implementing Java class name for the state.

Requires equality across input and output strings.

**J4 · Open** — §2, extension 1

Choose the trigger from the enclosing method, switch case or handler, with the specified fallback.

Requires context, value selection and a nonempty default value. The cases are assumed unambiguous in the source.

**J5 · Open** — §2, extension 2

Take the action from the send argument in the block or use the default when no send occurs.

No send is a negated existential over calls with an unbound witness. The alternative produces a value rather than zero transitions.

### R · [Relational database → RDF](https://www.w3.org/TR/rdb-direct-mapping/)

Marcelo Arenas, Alexandre Bertails, Eric Prud’hommeaux and Juan Sequeda, W3C Recommendation, 27 September 2012. Sections 2.1 and 3 specify how rows contribute to a graph. This adjacent data-mapping standard tests generalization beyond MDE examples.

**R1 · Weaker** — §3, row graph and row type triple

Give each row a type assertion using the row node and the table’s IRI.

> Each row shall correspond to exactly one type triple.

Count a row-associated triple in the type category. Neither subject identity nor the table IRI is checked.

**R2 · Weaker** — §3, literal triples and §2.1, NULL

Generate the prescribed literal triple for a populated cell and omit it for a NULL cell.

> For each cell C where C is populated, the graph shall contain exactly one literal triple T for C.

> For each cell C where C is null, the graph shall contain no literal triple T for C.

One Cell per row-column position, with a raw NULL flag and triple provenance. Count and absence are preserved. The subject, predicate, datatype and lexical value remain unchecked.

**R3 · Open** — §3, reference triples

Create a reference triple for a foreign key only when all its components are non-NULL, and do so whenever they are all present.

An arbitrary-length key needs universal quantification over its components. A schema-specific fixed arity is a different task.

**R4 · Open** — §2.1 and §3, reference object

Use the same node for a referenced row as the subject of its own assertions.

A general formulation must cover every reference triple including extra or untraced ones. A shared witness can show one good reference while another points elsewhere.

**R5 · Open** — §3, direct graph and table graph

The entire RDF graph is exactly the union of the specified row graphs.

Source coverage alone cannot exclude unexplained triples. Exact graph equality needs the reverse inclusion too.
