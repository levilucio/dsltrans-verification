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

## What the structural approach changes

For a fixed interpretation and fixed assumptions, replacing a hand-written dictionary with a generated one should preserve the verdict. The number of emitted properties is an implementation choice. A smaller vocabulary can expose work previously hidden inside a derived predicate, enable reuse of a general proof pattern, or reveal that a requirement cannot yet be expressed.

A practical rule for the compiler is to keep dependent witnesses together by default and split only through an equivalence established for the chosen pattern. Record any assumptions used in that equivalence alongside the generated properties. Report missing observations, unresolved readings and unsupported verification constructs separately.

## Proposed experiment

1. Freeze a candidate template language and generator. Use the 42 working readings from the three-domain study for development. Reserve an unseen metamodel and independently authored requirements for transfer. Keep unsupported cases in the denominator.
2. Start each domain with generated structure and an explicit correspondence convention. Record which readings need a local choice, a semantic extension, a new template or a verifier extension. Record author effort separately from property count.
3. Rename metamodel identifiers bijectively and rename the bound vocabulary consistently. Compare interpretations and obligations up to renaming and ordering. This tests independence from suggestive names. It cannot measure whether a human understood the wording.
4. Hold the interpretation fixed and compare proposed decompositions against an independent reading on small distinguishing outputs. Include the extra child, scalar plus array, split relay and swapped accounts. Separate structurally invalid targets from valid targets that violate the requirement. Finite tests can refute a proposed equivalence. General claims need a proof.

A first test would regenerate the structural portion of the Petri net dictionary from the two metamodels, supply the representative choices explicitly and replay P3. Success requires recovering the five checks or a proved equivalent, including rejection of the extra child. This would test the dictionary proposal without changing the existing decomposition at the same time.
