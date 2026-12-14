# Controlled English for model transformation requirements

**Working proposal 0.1 · 14 December 2026**

A domain expert should be able to describe the result of a translation using terms such as *course*, *grant*, *place* and *transition*. The language should make it clear which objects are being counted, which ones must be the same, and when nothing may be produced.

I propose **three sentence forms**, a dictionary for each pair of languages, and a small set of rules for combining sentences. The accompanying prototype takes controlled sentences as input. A person wrote the controlled readings in this study. Automatically choosing the intended reading of free prose is a separate research problem.

## 1. Begin with ordinary domain English

The entries below are proposed requirements inspired by the transformations. They are hypotheses to test. No stakeholder has endorsed them. The full set includes requirements that fail, requirements that the prover cannot decide, and requirements outside the proposed grammar.

| Transformation | What an expert might say | What the grammar needs to preserve |
| --- | --- | --- |
| SimplePDL → TINA | Give each work definition two places in the net. | Count places per work definition. |
| UML → Java | Each interface operation should appear once as a method of the corresponding Java interface. | Count within the right owner. |
| BibTeX → DocBook | List every author of an article exactly once under that article. | Keep the author and article bound together. |
| Class → Relational | Give each package exactly one schema under the database root for its model. | Limit the count to attached schemas. |
| Organization → Access Control | Collapse repeated delegations so that there is at most one grant from one role to another in the same direction. | Count per ordered pair of roles, irrespective of how many delegations there are. |
| Component → Deployment | In a two-hop route through three different components, the handoff must go through the very same deployed relay on both hops. | Share one intermediate object across two connections. |
| University → IT System | In the course register, make one entry against the student's account for each enrollment in a course offered by their department. Leave no entry for that student and course in any other case. | Preserve both the positive case and its complement. |
| BPMN → Petri net | Two direct alternatives between the same exclusive gateways must survive as separate transitions between the same two places. | Distinguish the transitions while sharing both endpoints. |
| Finite-state machine → Petri net | For a move between different states, generate one transition taking input from the old state's place and feeding the new state's place. | Use the same Petri net vocabulary even when arcs have a different representation. |

The most useful commonality is the **unit of the obligation**. “One per delegation” and “one per pair of roles” disagree as soon as the same two roles have two parallel delegations. A template with only a source noun and a target noun would miss that distinction.

## 2. A small language for authors

Angle brackets stand for blanks. Square brackets mark optional text. Replace a blank with a registered domain phrase or a role name. Sentence punctuation and words outside the blanks have fixed meanings.

### Form A · Direct correspondence

> Each ⟨source noun⟩ shall correspond to ⟨quantity⟩ ⟨target noun⟩.

- Each work definition shall correspond to exactly two places.
- Each student shall correspond to exactly one student account.
- Each state shall correspond to at most one place.

This is shorthand for counting all target objects of the stated kind that correspond to one source object. “Exactly one” leaves open whether two sources share that object. If a resource needs a place **of its own**, ask separately whether it may be shared.

### Form B · Count objects in a specified configuration

> For each ⟨source roles⟩ [where ⟨source conditions⟩], the ⟨result⟩ shall contain ⟨quantity⟩ ⟨target noun⟩ ⟨role⟩ [for ⟨source role⟩] [such that ⟨target facts⟩].

**Owner and member**

> For each article A and author H where A credits H, the bibliography shall contain exactly one author entry N for H such that an article entry E for A lists N.

**A prohibition**

> For each professor P and course C where P does not teach C, the register shall contain no grant G such that G is logged on a resource R for C and G is issued to a staff account A for P.

**A bound on an ordered pair**

> For each role A and another role B, the register shall contain at most one grant G such that G starts at a principal P for A and G ends at another principal Q for B.

Here G has no “for a delegation” qualification. All grants with the specified endpoints count. The word “another” makes distinctness explicit. Repeating an earlier name requires the very same object.

### Form C · Exhaustive conditional

> For each ⟨source roles⟩ [where ⟨scope⟩], if ⟨conditions⟩, the ⟨result⟩ shall contain ⟨quantity⟩ ⟨target pattern⟩, and none otherwise.

```
For each department D, student S and course C where D offers C,
if S belongs to D and S is enrolled in C,
the register shall contain exactly one grant G
such that G is logged on a resource R for C
and G is issued to a student account A for S,
and none otherwise.
```

**Where** selects which tuples the sentence talks about. **If** separates cases within that scope. A department that does not offer C imposes no obligation. A student outside the offering department triggers the zero case. Moving “S belongs to D” into the *where* clause would silently remove that prohibition.

| D offers C | S belongs to D | S enrolled in C | Matching grants |
| --- | --- | --- | --- |
| No | Either | Either | Outside scope |
| Yes | Yes | Yes | Exactly one |
| Yes | Yes | No | None |
| Yes | No | Yes | None |
| Yes | No | No | None |

A domain reviewer can resolve an important policy question by inspecting the fourth row. Should an enrolled visiting student receive a grant? The choice must be made independently of the current transformation.

## 3. What goes in the blanks?

| Slot | Admissible contents | Example | Generic interpretation |
| --- | --- | --- | --- |
| Source noun | A registered input kind | course | Source vertex type |
| Role | A capitalized name local to a sentence | C, Sender, Relay | One bound object |
| Source condition | A registered relation or attribute test | D offers C, C is abstract | Required edge or guard |
| Negative condition | A registered negative phrase between bound roles | P does not teach C | Excluded direct source edge |
| Result | The dictionary's name for the generated model | net, bibliography, register | Vocabulary context, no implicit container |
| Quantity | exactly k, at least k, at most k, no | exactly two | Bound on distinct values of one role or absence |
| Target noun | A registered output kind | grant | Target vertex type |
| Correspondence | for followed by an existing source role | a resource R for C | Declared source-to-target interpretation |
| Target fact | A registered typed relation with two endpoints | T takes input from P | Target edge or small graph pattern |
| Shared identity | A previously introduced name | Q | Reuse that vertex in the same match |

The prototype interprets “for” through a typed DSLTrans trace. This is a reviewable assumption. A rule traces every freshly created object to every matched source object. A trace may therefore be wider than the business notion of “represents”. SimplePDL S2 below is a real example. A future dictionary could instead assign a reviewed graph condition to “represents”.

A result noun such as “the database” names the output as a whole. To require membership under a particular database root, name the root and its link explicitly, as in R1.

### Domain vocabulary can hide structural detail

The expert should be able to say **T takes input from P** in both Petri net examples. The dictionary translates the phrase according to the particular target language.

| Surface phrase | BPMN → Petri net | FSM → Petri net |
| --- | --- | --- |
| T takes input from P | An InputArc linked to P by inputPlace and to T by outputTransition | An Arc linked to P by srcP and to T by dstT |
| T feeds Q | An OutputArc linked to T by inputTransition and to Q by outputPlace | An Arc linked to T by srcT and to Q by dstP |

These phrases describe ordinary arc incidence. They say nothing about a reachable marking, firing, guards or arc weights. Each occurrence introduces its own internal arc witness. The current injective pattern semantics therefore requires distinct arc objects across occurrences. Do not duplicate the same phrase to emphasize it.

### A larger example for a Petri net expert

```
For each exclusive gateway A, another exclusive gateway B,
sequence flow F and another sequence flow H
where F starts at A and F ends at B and H starts at A and H ends at B,
the net shall contain at least one transition T for F
such that T takes input from a place P for A
and T feeds another place Q for B
and another transition U for H takes input from P
and U feeds Q.
```

P and Q are introduced once and reused. T and U are explicitly different. This gives a joint witness of the two branches. It does not bound the total number of transitions. To require exactly one per flow, add a separate uniqueness obligation in the same source scope. Counting T inside this entire pattern would only count transitions participating in a full match.

To investigate “no extra input”, B2 forbids a transition with an input from the first gateway's place **and** an input from a different place. This reading needs the positive connection as well. If each gateway has one representative and each flow has one transition, the combination rules out additional input places for the chosen alternatives. It still permits parallel arcs from one place. A claim about availability of either branch at runtime needs additional semantics.

## 4. Grammar and binding rules

The following EBNF is the authoring grammar. Quoted phrases are literal. The executable Lark grammar obtains the lexical categories in capitals from the selected dictionary, except NAME and NUMBER.

```
sentence    = simple | scoped | partition ;
simple      = "Each" SRC "shall correspond to" quantity DST "." ;
scoped      = scope "," outcome "." ;
partition   = scope "," "if" conditions "," outcome "," "and none otherwise" "." ;
scope       = "For each" roles [ "where" conditions ] ;
roles       = role [ { "," role } "and" role ] ;
role        = [ "another" ] SRC NAME ;
conditions  = test { "and" test } ;
test        = NAME SOURCE_VERB NAME | NAME ADJECTIVE ;
outcome     = "the" RESULT "shall contain" quantity target
              [ "such that" fact { "and" fact } ] ;
quantity    = "no" | ( "exactly" | "at least" | "at most" ) NUMBER ;
target      = DST NAME [ "for" NAME ] ;
fact        = endpoint TARGET_VERB endpoint | NAME "also represents" NAME ;
endpoint    = NAME | ( "a" | "an" | "another" ) target ;
```

- A NAME starts with an uppercase ASCII letter and continues with letters or digits. Single letters are convenient in print. Longer names such as Sender and Receiver can help in an editor. NUMBER is one, two, three or a positive decimal integer. Use “no” for zero. Nouns use the dictionary's singular or plural form.
- Each source role is universally bound. Each declared output role is existential within a joint match. The head immediately after the quantity is the sole counted role. Auxiliary declarations use singular nouns. A bare name must already be in scope.
- Different declared roles on one side denote distinct objects. “Another” is mandatory when introducing a second object of the same declared type. To describe a loop, use the same name twice. An unrestricted phrase that allows equality and inequality may need separate cases. Subtype overlap also deserves explicit review.
- “And” joins facts under shared bindings. A period closes their scope. Several sentences impose a conjunction of whole contracts. Two uses of the same letter in different sentences do not share an existential witness.
- In Form C the if-list must consist of positive direct links between named roles. Negative direct links and registered Boolean filters may occur in where. The otherwise macro does not implement arbitrary logical negation. A negative source condition cannot introduce a new object.
- The prototype requires at least one correspondence in each output pattern. Pronouns, free synonyms, nested quantifiers and general disjunction are deliberately outside the grammar. “Each A has a B or a C” permits a mixture. Combining two global verification results with OR can reject that mixture.

## 5. Translation into generic transformation property patterns

Use one intermediate record per obligation. The role names, types and edge directions in that record come from the selected dictionary.

```
Scope       = source roles + required links + filters + excluded links
Witness     = target roles + required links + correspondences
Obligation  = for every Scope match, test Quantity on Witness projected to Root
Requirement = conjunction of Obligations
```

For one input match b, take the set of values of the counted role x across all injective joint output matches compatible with b. Denote it by Wₓ(b). The number of valid auxiliary bindings does not multiply the size of that set. A single grant matched through two auxiliary paths counts once. Different counted objects may reuse the same auxiliary objects in separate matches.

| English construction | Generic pattern | DSLTrans implementation |
| --- | --- | --- |
| Each A … k Bs | Count target objects for a single source role | One precondition role, one target role and a trace |
| at least / at most / exactly k | Lower bound, upper bound or equality on the size of Wₓ(b) | `atleast k x` / `atmost k x` / `exactly k x` |
| no matching object | No complete target witness | `postcondition absent` |
| where a named link is missing | Restrict the input matches | `without` on two bound endpoints |
| same / another | Identification or separation | Reuse a variable or declare another injective role |
| such that several facts hold | Joint existential pattern | One connected set of declarations and links when the facts connect them |
| if all conditions hold, and none otherwise | Conditional count plus one prohibition per failed condition | A conjunction with the original scope retained throughout |

**One sentence, three contracts.** For U2, keep the offer link in all three contracts. Write E for enrollment, D for local membership and n for the number of matching access records.

1. D and E imply n = 1.
2. Missing D implies n = 0.
3. Missing E implies n = 0.

If D and E hold the first clause binds the count. Otherwise at least one of the last two binds it to zero. The reverse implication follows by the same cases. This establishes equivalence to the selected conditional for all nonnegative n. It depends on using exactly the same access-record pattern in each clause. The compiler emits the two prohibitions separately because a single block excluding both links would only apply when **both** were absent.

**One phrase, two obligations.** In S4, “a place of its own” is read as coverage plus non-sharing. Each resource has at least one resource place. No two different resources share a resource place. That still permits several exclusive places per resource. “Exactly one of its own” needs a stronger first clause.

**One important difference between two counterexamples.** A transformation counterexample refutes a generated contract on an actual execution. A translation counterexample exhibits an input and output on which the reviewed reading and the contracts disagree. The second can expose a bad formalization even if every generated contract passes on the current implementation.

## 6. Pilot results and the next design decision

The source for this exploratory study is [levilucio/dsltrans-verification at 5e7ae3a](https://github.com/levilucio/dsltrans-verification/tree/5e7ae3ac79131370857f0e4ca246ae114f9d367f/packages/prover/examples). I inspected the metamodels, rules and existing examples, drafted 32 candidate requirements in domain language, then wrote controlled readings and factored out the grammar. The examples influenced the grammar. This is a development set with no independent evaluation of how often an expert would accept the readings.

| Stage | Result |
| --- | --- |
| Ordinary English | 32 candidate requirements across nine transformations |
| Controlled readings | 26 candidates received a proposed reading, some explicitly qualified. Six remain open. |
| Sentences | 27 controlled sentences. S4 needs two sentences. |
| Compilation | 29 DSLTrans contracts. U2 expands into three. All 29 parsed and passed the structural type checks. |
| Conclusive results | 16 HOLDS and 4 VIOLATED. All 20 had an agreeing concrete example with a matching precondition. |
| Proof limits | 7 UNKNOWN on UML, BibTeX and FSM examples with unbounded attribute domains. |
| Withheld | 2 BPMN contracts. The current example requires both process and subprocess containment, while the certificate checker permits a single container. The required source fragment has no legal instance under these checks. |

The most informative results came from changing **the scope of a count**. R1 holds for attached schemas while R2 fails for all traced schemas of a package with an abstract class. A1 holds for one delegation while A2 fails for an ordered pair. U2 holds for local enrollment with an explicit negative branch while U4 fails for a visitor. S2 shows why the dictionary's definition of correspondence needs independent review.

For requirements outside the core, keep the original English and record the precise missing construct. U5 needs a comparison of collection sizes. D4 needs a check starting from arbitrary output objects. R4 and L3 need comparisons of values. J2 needs an observable order. B3 needs behavioural semantics. These gaps have different remedies. A grammar addition alone cannot supply a missing fact in a metamodel.

**Recommended next experiment.** Freeze this grammar and dictionary format. Ask domain experts to supply fresh sentences before seeing the templates. Have two people independently propose readings. For each disagreement, show a small pair of translations that differ on just the disputed point. Record whether the accepted reading and the generated contracts are equivalent, stronger, weaker, incomparable or unresolved. Keep that judgment separate from the verifier verdict. In particular, a grammar acceptance rate is not a measure of semantic accuracy.

## 7. Requirement catalogue

Each entry preserves the original candidate, the proposed controlled reading where available, a review note and the result for each generated contract. The accompanying archive contains the machine-readable corpus, dictionaries, grammar, intermediate records, generated DSLTrans property blocks, checks and detailed results.

### [University to IT system](https://github.com/levilucio/dsltrans-verification/blob/5e7ae3ac79131370857f0e4ca246ae114f9d367f/packages/prover/examples/university2itsystem_concrete.dslt)

**U1** · Give each student a single account in the generated directory.

> Each student shall correspond to exactly one student account.

`CDEU1Part1` HOLDS

“One” counts distinct StudentAccount objects per student. Sharing would need a separate prohibition.

**U2** · In the course register, make one entry against the student's account for each enrollment in a course offered by their department. Leave no entry for that student and course in any other case.

> For each department D, student S and course C where D offers C, if S belongs to D and S is enrolled in C, the register shall contain exactly one grant G such that G is logged on a resource R for C and G is issued to a student account A for S, and none otherwise.

`CDEU2Part1` HOLDS · `CDEU2Part2` HOLDS · `CDEU2Part3` HOLDS

The reviewed policy excludes visiting students. A grant is identified through its linked account and resource, without requiring the grant itself to carry either trace.

**U3** · The register must never show a grant to a professor for a course they do not teach.

> For each professor P and course C where P does not teach C, the register shall contain no grant G such that G is logged on a resource R for C and G is issued to a staff account A for P.

`CDEU3Part1` HOLDS

“No grant” concerns the structure of the generated register. It does not assert runtime enforcement.

**U4** · Every student should have a grant for every course they take, including courses in other departments.

> For each student S and course C where S is enrolled in C, the register shall contain at least one grant G such that G is logged on a resource R for C and G is issued to a student account A for S.

`CDEU4Part1` VIOLATED

The unrestricted reading deliberately includes visitors. A local-only rule leaves the visiting student without a record.

**U5** · There should be exactly as many student accounts as students, including students who take no courses.

Open. This compares two unbounded totals. One account per student alone permits shared accounts and unrelated extras.

### [Component to deployment](https://github.com/levilucio/dsltrans-verification/blob/5e7ae3ac79131370857f0e4ca246ae114f9d367f/packages/prover/examples/component2deployment_concrete.dslt)

**D1** · Keep parallel dependencies separate even when they connect the same two components in the same direction.

> For each component A, another component B, dependency D and another dependency E where D starts at A and D ends at B and E starts at A and E ends at B, the deployment shall contain at least one connector X for D such that X starts at a node P for A and X ends at another node Q for B and another connector Y for E starts at P and Y ends at Q.

`CDED1Part1` HOLDS

The proposed reading covers different endpoint components. It requires two distinct connectors sharing the same two nodes. Review loopback dependencies separately.

**D2** · When a component depends on itself, omit the loopback connector.

> For each component A and dependency D where D starts at A and D ends at A, the deployment shall contain no connector X for D.

`CDED2Part1` HOLDS

Reusing A at both ends expresses a loop without naming a second component.

**D3** · In a two-hop route through three different components, the handoff must go through the very same deployed relay on both hops.

> For each component A, another component B, another component C, dependency D and another dependency E where D starts at A and D ends at B and E starts at B and E ends at C, the deployment shall contain at least one connector X for D such that X starts at a node P for A and X ends at another node Q for B and another connector Y for E starts at Q and Y ends at another node R for C.

`CDED3Part1` HOLDS

Both hops bind Q. Separate sentences could select different deployed nodes for the same relay.

**D4** · Every connector in the deployment should be justified by some source dependency.

Open. This quantifies over arbitrary output connectors, including untraced ones. Checking every source dependency in the forward direction leaves those extras unconstrained.

### [SimplePDL to TINA](https://github.com/levilucio/dsltrans-verification/blob/5e7ae3ac79131370857f0e4ca246ae114f9d367f/packages/prover/examples/simplepdl2tina_concrete.dslt)

**S1** · Give each work definition two places in the net.

> Each work definition shall correspond to exactly two places.

`CDES1Part1` HOLDS

The count says nothing about which of the two places is a pre-place or post-place.

**S2** · Each work definition should have just one transition, even when it participates in a sequence.

> Each work definition shall correspond to exactly one transition.

`CDES2Part1` VIOLATED

Sequence2Arc creates extra transitions and traces both to both work items. Verify whether provenance captures the intended meaning of “its transition”.

**S3** · A sequence from a work definition back to itself must not introduce an arc.

> For each sequence S and work definition W where S starts at W and S ends at W, the net shall contain no arc A for S.

`CDES3Part1` HOLDS

One work definition fills both roles. The rule matching two distinct work definitions cannot fire in this case.

**S4** · Every resource needs a place of its own in the generated resource pool.

> Each resource shall correspond to at least one resource place.

`CDES4aPart1` HOLDS

> For each resource A and another resource B, the net shall contain no resource place P for A such that P also represents B.

`CDES4bPart1` HOLDS

The two contracts require existence and prohibit sharing. The resource pool is read as the set of generated ResourcePlace objects. Membership under a particular net would require an explicit link.

### [Class to relational database](https://github.com/levilucio/dsltrans-verification/blob/5e7ae3ac79131370857f0e4ca246ae114f9d367f/packages/prover/examples/class2relational_concrete.dslt)

**R1** · Give each package exactly one schema under the database root for its model.

> For each model M and package P where M contains P, the database shall contain exactly one schema S for P such that a database root R for M includes S.

`CDER1Part1` HOLDS

Only a schema linked to the corresponding database root qualifies.

**R2** · Even when a package contains an abstract class, there should be no second schema for the package, including unattached schemas.

> For each model M, package P and class C where M contains P and P declares C and C is abstract, the database shall contain at most one schema S for P.

`CDER2Part1` VIOLATED

The unrestricted count includes unattached schemas. The abstract-class rule can create a second one. The input filter uses the declared isAbstract Boolean.

**R3** · A database must never include a schema for a package outside its model.

> For each model M and package P where M does not contain P, the database shall contain no schema S for P such that a database root R for M includes S.

`CDER3Part1` HOLDS

The negative condition excludes a particular ownership link. It does not require the package to be unowned.

**R4** · Keep the package name as the schema name.

Open. Requires an equality between a source attribute and a target attribute. A correspondence does not entail equal values.

### [Organization to access control](https://github.com/levilucio/dsltrans-verification/blob/5e7ae3ac79131370857f0e4ca246ae114f9d367f/packages/prover/examples/organization2accesscontrol_concrete.dslt)

**A1** · Each delegation between different roles in one organization must produce a single correctly directed grant.

> For each organization O, role A, another role B and delegation D where O lists A and O lists B and O records D and D starts at A and D ends at B, the register shall contain exactly one grant G for D such that G starts at a principal P for A and G ends at another principal Q for B.

`CDEA1Part1` HOLDS

One grant per delegation and endpoints. This permits parallel grants arising from different delegations.

**A2** · Collapse repeated delegations so that there is at most one grant from one role to another in the same direction.

> For each role A and another role B, the register shall contain at most one grant G such that G starts at a principal P for A and G ends at another principal Q for B.

`CDEA2Part1` VIOLATED

One grant at most per ordered pair of distinct roles, including all delegations. Two parallel delegations produce two grants in the control model. Interpreting “collapse” as requiring existence as well would need A1 or an appropriate existence clause.

**A3** · A delegation between different roles must never give rise to a grant in the reverse direction.

> For each role A, another role B and delegation D where D starts at A and D ends at B, the register shall contain no grant G for D such that G starts at a principal P for B and G ends at another principal Q for A.

`CDEA3Part1` HOLDS

A reversed grant must be traced to that delegation. An independently authorized reverse delegation remains legal.

### [BPMN to Petri net](https://github.com/levilucio/dsltrans-verification/blob/5e7ae3ac79131370857f0e4ca246ae114f9d367f/packages/prover/examples/bpmn2petri_concrete.dslt)

**B1** · Two direct alternatives between the same exclusive gateways must survive as separate transitions between the same two places.

> For each exclusive gateway A, another exclusive gateway B, sequence flow F and another sequence flow H where F starts at A and F ends at B and H starts at A and H ends at B, the net shall contain at least one transition T for F such that T takes input from a place P for A and T feeds another place Q for B and another transition U for H takes input from P and U feeds Q.

`CDEB1Part1` WITHHELD

The reading covers distinct gateways with two direct flows. It requires a joint configuration and allows additional transitions. It makes no claim about reachable markings.

**B2** · Do not add synchronization to either alternative. Each transition should take input only from the first gateway's place.

> For each exclusive gateway A, another exclusive gateway B, sequence flow F and another sequence flow H where F starts at A and F ends at B and H starts at A and H ends at B, the net shall contain no transition T for F such that T takes input from a place P for A and T takes input from another place Q.

`CDEB2Part1` WITHHELD

A prohibition of an extra distinct input place. Retain B1 and review the identity assumptions described in the main text. An extra arc from the same place is a separate issue.

**B3** · Keep both alternatives available whenever the first gateway is reached.

Open. Availability is a behavioural statement requiring markings and firing semantics. Structural incidence alone cannot establish it.

### [UML to Java](https://github.com/levilucio/dsltrans-verification/blob/5e7ae3ac79131370857f0e4ca246ae114f9d367f/packages/prover/examples/uml2java_concrete.dslt)

**J1** · Each interface operation should appear once as a method of the corresponding Java interface.

> For each interface I and operation O where I declares O, the Java model shall contain exactly one method M for O such that an interface declaration D for I declares M.

`CDEJ1Part1` UNKNOWN

Count methods linked to the interface declaration. The contract still needs review if “once” excludes unlinked extra methods too.

**J2** · The order of parameters in a generated method must match their order in the operation.

Open. The author needs an ordering relation or position attributes and a preservation rule. An unordered association cannot distinguish permutations.

**J3** · Every enumeration literal should become exactly one constant inside its own enum.

> For each enumeration E and literal L where E declares L, the Java model shall contain exactly one constant C for L such that an enum declaration D for E declares C.

`CDEJ3Part1` UNKNOWN

The same owner-and-member construction as J1 with a different vocabulary.

### [BibTeX to DocBook](https://github.com/levilucio/dsltrans-verification/blob/5e7ae3ac79131370857f0e4ca246ae114f9d367f/packages/prover/examples/bibtex2docbook_concrete.dslt)

**L1** · List every author of an article exactly once under that article.

> For each article A and author H where A credits H, the bibliography shall contain exactly one author entry N for H such that an article entry E for A lists N.

`CDEL1Part1` UNKNOWN

Author identity is the input Author object. Identification by human name, ordering and exact spelling are separate decisions.

**L2** · Do not add a subject term to a book for a keyword that does not belong to it.

> For each book B and keyword K where B does not use K, the bibliography shall contain no subject term S for K such that a book entry E for B lists S.

`CDEL2Part1` UNKNOWN

An entry for another book's keyword must not be listed on this book. Terms without a keyword correspondence fall outside this reading.

**L3** · Keep the authors' names in the original spelling, including accents.

Open. Exact string preservation, including normalization policy, needs an explicit value comparison.

### [Finite-state machine to Petri net](https://github.com/levilucio/dsltrans-verification/blob/5e7ae3ac79131370857f0e4ca246ae114f9d367f/packages/prover/examples/fsm2petrinet_concrete.dslt)

**F1** · A state should be represented by one place in its machine's net.

> For each state machine M and state S where M includes S, the net shall contain exactly one place P for S such that a net N for M includes P.

`CDEF1Part1` UNKNOWN

Count only the state's places belonging to the matching machine's net.

**F2** · For a move between different states, generate one transition taking input from the old state's place and feeding the new state's place.

> For each state A, another state B and move F where F starts at A and F ends at B, the net shall contain exactly one transition T for F such that T takes input from a place P for A and T feeds another place Q for B.

`CDEF2Part1` UNKNOWN

“Taking input from” and “feeding” use the same domain phrases as B1 but expand through a single Arc class. Different endpoint states are required.

**F3** · There must be no more than one place for each state.

> Each state shall correspond to at most one place.

`CDEF3Part1` UNKNOWN

This upper bound permits an omitted state. It also counts places unattached to any net.
