# Structural dictionaries and the decomposition of transformation requirements

Research note · 31 December 2026 · Controlled Domain-Specific English (CDSE)

Can an engineer specify a transformation over a previously unseen language without first writing a dictionary? And if we derive the dictionary mechanically, can we still translate one sentence into several independently checkable DSLTrans properties?

**The two questions meet at the interpretation of a requirement.** A dictionary determines what the compiler can observe. A decomposition determines which observations must be made together. We can develop these parts separately if the interpretation passed between them preserves identity, scope and the assumptions used in the proof.

## Why start with structure?

During research we work backwards from requirements. We try candidate predicates across Petri net → Statechart, UML → Java and annotated Java → relational schema, then look for recurring constructions such as *its own*, *only* and *none otherwise*. Both the grammar and the division of responsibility between grammar and dictionary are still open.

In use, the direction should reverse. Each template should specify the types of predicates it accepts and any laws it relies on. A generator can then enumerate the predicates available from an unfamiliar metamodel. A signature tells us what can fill a slot. Several type-correct choices may express different intentions.

Suppose a university can own, fund and collaborate with a department. All three relations have the same endpoints. The phrase *a department in a university* leaves the intended relation open. Even perfectly descriptive names cannot settle which one the author meant. With opaque identifiers, the same formal choices remain available.

The working hypothesis is that a useful fraction of requirements can be expressed with mechanically derived observations, generic logical operators and explicit choices made while writing the requirement. How large that fraction is remains an empirical question.

## What should happen when a new language arrives?

| Source of knowledge | What it supplies | How to handle it |
| --- | --- | --- |
| Structural dictionary for each language | Class membership, declared attributes, association ends, navigation in either direction, inheritance, containment and declared bounds where supported | Generate deterministically from the metamodel. Retain qualified identifiers, types and directions. |
| Linguistic vocabulary | Phrases such as *taught by* for inverse navigation along `teaches` | Offer a controlled spelling for every supported structural choice. An LLM may suggest alternatives. Display the binding and resolve ambiguity locally. |
| Correspondence evidence | Which output represents a given input in a particular role | State the trace convention or supply an independently justified relation. Neither metamodel alone determines this. |
| Optional semantic extensions | Resolved Java declarations, persistence defaults or other observations requiring additional knowledge | Give each extension an explicit definition, inputs, scope and trust assumptions. Report unsupported interpretations. |

For the university example, show the three candidate navigations when the author writes *in*. Record the chosen relation in the requirement. Reuse an approved wording within its scope and revalidate it when the metamodel changes. A choice for this sentence should never silently redefine *in* everywhere.

The editor should work with the LLM disabled. The engineer can select existing roles without writing predicates. If a necessary observation is unavailable, the editor should explain what is missing. A plausible guess followed by a successful proof can give false confidence.

Two boundaries deserve particular care.

- A typed DSLTrans trace can relate a fresh object to several source objects matched by its creator. Whether that evidence captures *represents* is a modeling decision. The [pilot](pilot/Controlled-English-DSLTrans.md) discusses this issue. Inferring the correspondence from the very edge under test would make the check circular.
- A Java field written as `Department` may resolve to `hr.Department` or `sales.Department`. The requirement may concern spelling or declaration identity. The latter requires a resolution environment and a resolver, unless the model already exposes the resolved declaration.

## Two separate correctness questions

Let $D(x)$ denote observations of artifact $x$. Hold the other artifact, configuration, correspondence evidence and snapshot fixed in context $c$. For the chosen family of readings $r$, a necessary information condition is

$$
D(x)=D(y) \implies V(r,x,c)=V(r,y,c) \quad \text{for every } r,c.
$$

If the intended verdict $V$ changes while the observations stay identical, no combination of properties using only those observations can recover the distinction. Passing this test still leaves open whether the verifier can express the necessary operations.

Once the author has selected a reading, let $q$ denote its typed interpretation. It must record the source bindings and guards, target roles, shared variables, distinctness constraints, correspondence definitions and the population over which each count ranges. Alternative readings are choices for the author. Conjoining them would silently strengthen the requirement.

For each admissible execution $e$ under explicit assumptions $A$, the compilation goal is

$$
A(e) \implies \left( \mathrm{Meaning}(q,e) \iff
\bigwedge_{p \in \mathrm{compile}(q)} \mathrm{Holds}(p,e) \right).
$$

Define the meaning of $q$ independently of the compiler. One implication guards against rejecting permitted outputs. The other guards against accepting faulty ones. Verification of one transformation can succeed under several inequivalent readings.

The [Lean theorem `compileCorrect`](../../../lean/DSLTrans/Requirements.lean) establishes equivalence for four interpreted phrase constructors and their lists of propositions. It assumes vocabulary and scope resolution. Proving that an editor selects the intended relations and that emitted DSLTrans blocks implement those propositions remains separate work.

## What we already formalized in Lean

The earlier signature sketch used source and target predicates of types `S → Prop` and `T → Prop`, correspondences of type `S → T → Prop` and containment of type `T → T → Prop`. The current Lean development captures much of that interface **at the point where a template consumes its predicates**. The steps that select and interpret dictionary entries are still open.

[Graph.lean](../../../lean/DSLTrans/Graph.lean) supplies the structural vocabulary for source graphs. `Arc` records a relation and its direction. `Schema` describes typing, demands, bounds, functionality and containment. `Valid` states when a graph meets those constraints. This distinction between declaring a law and showing that it holds matters whenever we use a law to simplify a requirement.

[Requirements.lean](../../../lean/DSLTrans/Requirements.lean) gives each interpreted template its own signature.

```lean
inductive Phrase (I G : Type) where
  | own (O : I → Obj → Prop)
  | singleton (O B : I → Obj → Prop) (C : Obj → Obj → Prop)
  | partition (guards : List G) (test : I → G → Prop) (positive zero : I → Prop)
  | incidence (source target : I → Prop)
```

Here `I` indexes eligible source bindings. A binding can be a whole tuple, such as a department, student and course. `G` indexes guard tests. `Obj` is an output object at the chosen snapshot. For P3, `O i` selects the OR representatives of place `i`, `B i` its basic representatives and `C o x` the immediate containment edge. The template supplies the quantifiers. The caller supplies the relations.

This explains exactly how an incorrect dictionary can survive a correct proof. Substitute for `C` a relation that keeps only basic children. It has the right Lean type. `compileCorrect` still holds for that interpretation, yet both sides miss an extra hyperedge. The missing obligation is to show that the supplied relation denotes **all** children along the selected association within the agreed scope.

## A proposed interface for generated and human contributions

Keep `Phrase` as the semantic destination. Put a small typed language of references in front of it. A predicate of type `Obj → Obj → Prop` alone cannot tell a compiler which association to emit or which endpoint to count. A reference can retain both pieces of information and have a separately defined interpretation.

| Step | What to keep | What to establish |
| --- | --- | --- |
| Generate | Qualified class and association identifiers, direction, declared extent and bounds | Each supported reference denotes the corresponding model observation, including the full subtype range. |
| Resolve | Selected references, scope, correspondence convention and approved wording | A new alias for an existing reference leaves its interpretation unchanged. Preserve prior bindings or flag a conflict. |
| Extend | Explicit definition and dependencies for a genuinely new predicate | Check the definition against the supported operations or expose the extra assumption. Approving a word cannot establish a semantic law. |
| Interpret | A resolved template with its source bindings and output relations | Relate the author-approved reading to `meaning` of the resulting `Phrase`. Then reuse `compileCorrect`. |

For example, choosing *funded by* instead of *owned by* changes the requirement. Choosing *receives funding from* for the same directed reference can preserve it. Store the selected reference with the requirement so that adding another synonym tomorrow cannot silently change yesterday’s proof obligation. Human review settles which reading was intended. Lean can check what follows from the recorded choice.

## When does one sentence need several properties?

The [CDSE 0.2 catalogue](patterns/requirements.tsv) and [property map](patterns/results/groups.json) contain 17 sentences. Ten map to one obligation and seven to several. The 28 references identify 24 distinct obligations after sharing within each transformation. These are counts for this compiler and catalogue. They establish neither a minimum number of properties nor coverage on unseen languages.

### A safe split depends on a sufficiently broad observation

> Each place shall have its own OR state containing only its corresponding basic state.

For P3 at initialization, the [generated properties](patterns/results/pn2sc_init.dslt) give five checks.

| Property | Obligation |
| --- | --- |
| CDSE2 | Each place has exactly one corresponding OR state. |
| CDSE3 | Distinct places cannot share an OR state. |
| CDSE1 | Each place has exactly one corresponding basic state. |
| CDSE4 | Exactly one corresponding basic state is inside a corresponding OR state for that same place. |
| CDSE5 | The corresponding OR state has exactly one immediate State child, regardless of the child’s trace. |

The uniqueness checks force the membership test to concern the intended representatives. The last check deliberately widens the population. Add a hyperedge alongside the basic state and only CDSE5 fails. A dictionary exposing only corresponding basic children would hide precisely this fault.

This is a concrete opportunity to simplify the current dictionary. The [compiler](patterns/compiler.py) reads the reviewed `contents` entry in [pn.json](patterns/pn.json). The [Chart metamodel](../examples/pn2sc_init_concrete.dslt) already declares `contains` from `OrState` to `State`, with `Basic` and `HyperEdge` among its subtypes. Once the author selects this relation, its declared endpoint supplies the full range for *no other child along this relation*. The template must still distinguish that reading from *no other basic child*. If several containment relations exist, *all contents* may require their union.

The [UML → Java rules](../examples/uml2java_concrete.dslt) illustrate the same distinction. For a fixed property and role, a scalar field alongside an array satisfies *exactly one array field*. It violates *exactly one field, which is an array*. A safe split for the latter counts all corresponding fields and requires an array witness in that same population. Uniqueness forces the witness to be the sole field.

### A joint witness can be indispensable

In [D3, property CDSE4](patterns/results/component2deployment.dslt), the first connector ends at node $Q$ and the second starts at that same $Q$. For a fixed source binding, the following implication generally fails.

$$
(\exists q\, L(q)) \land (\exists q\, R(q))
\;\not\Rightarrow\; \exists q\, (L(q) \land R(q)).
$$

Two different nodes representing the middle component can satisfy the separate checks while the path is broken. Repeating the variable name in two properties cannot bind the witnesses together. Keep the two hops in one match.

There is a useful conditional result here. If both witnesses must belong to the same set of representatives for the middle component, and that set has **at most one** member, the two existential witnesses coincide. This repairs the displayed implication. A split of the full D3 pattern would still have to preserve all other constraints, including distinctness across the two halves. Adding uniqueness as a new demand could strengthen the original sentence. Use it only when justified by the specification or separately established assumptions.

### A metamodel can change which splits are valid

Consider *Every professor in a department becomes a staff account in that department’s group*. Swap the accounts of two departments. Each account still has a group and each group still has an account. Even the [target multiplicity](../examples/university2itsystem_concrete.dslt) of one group per account permits this swap. The check must retain the link between the original professor–department pair and the corresponding account–group pair.

By contrast, if target conformance is established, that same multiplicity rules out an additional group for an account already linked correctly. A declared target bound is itself something a faulty transformation can violate. A compiler that relies on it must state whether conformance is assumed, proved separately or checked as part of the obligation.

### Two different reasons to use metamodel facts

The generated dictionary could supply predicates for writing requirements and evidence for deciding which decompositions apply. The latter requires an explicit chain from a declaration to a fact about the models being checked.

There is already a useful precedent in [Factoring.lean](../../../lean/DSLTrans/Factoring.lean). For structural blocks with local links and traces and disjoint variable sets (`splitOK`), `split_exact` retains the obligation that witnesses in different blocks are distinct. If their allowed concrete class sets are disjoint across blocks, `factor_independent` proves that separate witnesses suffice. A generator could compute these class sets from a metamodel with a justified interpretation of inheritance. Comparing two class names alone would be unsound if their subtype ranges overlap.

The relay example asks for the opposite guarantee. Separate witnesses there must **coincide** at the shared node. The disjoint-block theorem does not apply. A possible next theorem would use functionality of the specific representative relation and retain the other cross-block constraints. A functional association elsewhere in the metamodel says nothing about the uniqueness of a trace-based representative.

This suggests a reusable division of work. Prove a decomposition once under explicit hypotheses, then check those hypotheses for each instantiation. If a hypothesis cannot be established, retain a joint property where expressible or report the unsupported case. Do not silently add an extra obligation that changes which transformations satisfy the sentence.

## What the structural approach changes

For a fixed interpretation and fixed assumptions, replacing a hand-written dictionary with a generated one should preserve the verdict. The number of emitted properties is an implementation choice. A smaller vocabulary can expose work previously hidden inside a derived predicate, enable reuse of a general proof pattern, or reveal that a requirement cannot yet be expressed.

A practical rule for the compiler is to keep dependent witnesses together by default and split only through an equivalence established for the chosen pattern. Record any assumptions used in that equivalence alongside the generated properties. Report missing observations, unresolved readings and unsupported verification constructs separately.

## Why composition is fundamental and the property count is contingent

Keep semantic composition and its inverse, sound decomposition, as first-class operations. Whether a sentence produces one property or five depends on the target language and the compiler. If a future backend directly expresses a total injective correspondence, *its own* could compile to one property. Its equivalence to per-source uniqueness together with non-sharing would still justify an alternative implementation and separate diagnostics.

For fixed dictionary interpretation and assumptions, regard compilation as a relation between a reading and **any finite set of properties** satisfying the equivalence above. A singleton is a direct translation. Several sets may be equivalent. Failure to find a translation in one compiler does not establish inexpressibility. When alternatives exist, compare them on the same verdicts, including counterexamples, before measuring cutoff sizes, verification time, reuse and diagnostic value. A smaller set need not cost less to prove.

A simple limit on decomposition follows by recombination. Fix Alice, Bob and two accounts X and Y. Both assignments (X,Y) and (Y,X) give each student their own account. Any conjunction of tests where each test sees only one student's assignment and the same fixed background must also accept (X,X). Alice's assignment passes in the first world and Bob's in the second. If all three worlds are admissible, non-sharing needs a joint observation or equivalent global evidence. Adding more tests with the same restricted view cannot help.

This separates two forms of information loss. An observation can hide a distinction, as when only array fields are visible. A split can discard a dependence between otherwise visible observations, as when two students' choices must be compared. A useful research question is which observations must remain available **together**. A lower bound on observation scope alone gives no lower bound on the number of properties or on a verification cutoff.

## Proposed experiment

1. Freeze a candidate template language and generator. Use the 42 working readings from the three-domain study for development. Reserve an unseen metamodel and independently authored requirements for transfer. Keep unsupported cases in the denominator.
2. Start each domain with generated structure and an explicit correspondence convention. Record which readings need a local choice, a semantic extension, a new template or a verifier extension. Record author effort separately from property count.
3. Rename metamodel identifiers bijectively and rename the bound vocabulary consistently. Compare interpretations and obligations up to renaming and ordering. This tests independence from suggestive names. It cannot measure whether a human understood the wording.
4. Hold the interpretation fixed and compare proposed decompositions against an independent reading on small distinguishing outputs. Include the extra child, scalar plus array, split relay and swapped accounts. Separate structurally invalid targets from valid targets that violate the requirement. Finite tests can refute a proposed equivalence. General claims need a proof.

A first test would regenerate the structural portion of the Petri net dictionary from the two metamodels, supply the representative choices explicitly and replay P3. Success requires recovering the five checks or a proved equivalent, including rejection of the extra child. This would test the dictionary proposal without changing the existing decomposition at the same time.

## First experimental results · 31 December 2026

[Reproduction, dictionaries and results](structural/README.md) · [42 readings with individual assessments](structural/readings.md)

Seven readings had a direct encoding in the tested positive fragment of Rexford's templates, including one reading expressed by two clauses. That is a demonstrated lower bound on this catalogue. The remaining cases include six readings about later reduction stages, missing observations and untested language constructs. The [named clauses](structural/sentences.tsv) require explicit role choices. No synonym inference was necessary.

- **Dictionary sufficiency.** The declared endpoint of `contains` recovered the broader State population. With the representative roles selected explicitly, the separate CDSE P3 expansion reproduced all five reference property ASTs. Only the broad count detected the added hyperedge in each of 16 outputs.
- **Scope of the requirement.** Positive arc preservation accepted 81 of 256 input/output pairs. Sixty-five had additional arcs. Adding the two existing prohibitions selected exactly the 16 equal pairs. The stronger reading requires a decision by the author.
- **Missing operators.** All structural owner checks survived nine changes to Java field names, static flags and class abstractness. A separate concrete test of a generic copy condition caught all nine using existing observations.
- **Missing observations.** Java-to-relational placement was expressible for preselected fields. Adding an explicit relationship marker enabled an FK-owner check. That check was insensitive to a wrong referenced table. The marker and the endpoint comparison require their own justification.

These finite checks support studying two axes independently. Vary the available observations while holding the logic fixed, then vary the logic on exactly the same observations. Neither an increase in property count nor a larger vocabulary alone measures success.
