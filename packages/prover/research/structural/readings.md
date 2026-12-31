# Reading-by-reading assessment

This is a manual assessment against a fixed positive template fragment. Each row describes a reading of an earlier source clause. Rows can overlap. The **Direct** rows have editor clauses and concrete replays in the [experiment](README.md). All other assignments describe the first practical obstacle we identified, with secondary obstacles in the explanation. They are hypotheses for review, not impossibility theorems.

- **Direct** uses the unmodified metamodel vocabulary, with explicit author bindings and the declared trace convention.
- **Scope** needs an additional restriction or a supplied semantic observation to make the tested structural pattern applicable.
- **Operator** needs extra logic even with the relevant structural observation available, such as a count, equality or exclusion.
- **Model** needs an additional observation, resolution policy or evidence outside the selected metamodels.
- **Stage** refers to behaviour after the initialization snapshot.

## Petri net → Statechart

| ID | Reading | Assessment | Reason | Distinguishing change | Source clause |
| --- | --- | --- | --- | --- | --- |
| PN01 | Each place gets a basic state. | Direct | Existence of a traced Basic. No uniqueness reading. | Omit the state of one isolated place. | §2.2, place |
| PN02 | Each place has one OR representative, distinct for distinct places. | Operator | A positive witness permits sharing and duplicates. Require uniqueness plus non-sharing. | Give two places the same OR state. | §2.2, equivalence |
| PN03 | The OR state's immediate children consist solely of that place's basic state. | Operator | PN03weak checks membership. Only needs a count over the complete range. P3 adds representative assumptions. | Keep that state and add a hyperedge as a child. | §2.2, containment |
| PN04 | Each transition gets a hyperedge. | Direct | Existence of a traced HyperEdge. Sharing is a separate restriction. | Omit one hyperedge. | §2.2, transition |
| PN05 | Copy the place name to its basic state. | Model | The structural Petri and Chart fragments omit names. Copying would additionally need a value operator. | Change the name while keeping the trace. | §2.2, place name |
| PN06 | Copy the transition name to its hyperedge. | Model | Same omission for Transition and HyperEdge. | Swap two unequal names. | §2.2, transition name |
| PN07 | If a place feeds a transition, its OR representative precedes that transition's hyperedge. | Direct | Use the inputArc source pair, both traces and next in the declared direction. Positive, existential reading. | Substitute the representative of another place. | §2.2, arcs |
| PN08 | If a transition outputs to a place, its hyperedge precedes that place's OR representative. | Direct | Use the outputArc pair and reverse the roles of the OR and hyperedge representatives. | Reverse just this link. | §2.2, arcs |
| PN09 | Several input places qualify on the input side only if all have identical incoming and outgoing transition sets. | Stage | A reduction guard compares two entire neighbourhoods. Outside initialization. | Use equal degrees but different neighbours. | §2.3.1, AND guard |
| PN10 | After a legal OR merge, the new OR state's child set is the union of the two old child sets. | Stage | A merge needs two snapshots and set union. | Drop a child from the second set. | §2.3.2, OR effect |
| PN11 | The final result contains exactly one Statechart. | Stage | No chart root class in this fragment. Also requires a global count after reduction. | Include a second chart without a trace. | §2.4, output |
| PN12 | Run reductions to a point where no further rule applies. | Stage | Need a reduction relation, reachable state and enabledness. | Stop while a legal OR step remains. | §2.4, termination |
| PN13 | For inputs in the stipulated class, one place remains at termination. | Stage | Need a reducibility condition, residual net and final count. | Leave two places. | §2.4, reducible class |
| PN14 | For those inputs the corresponding AND state is parentless and is the chart's top state. | Stage | No final AND state, parentless test or top relation in the fragment. | Point the chart at another root. | §2.4, top state |

## UML → Java

| ID | Reading | Assessment | Reason | Distinguishing change | Source clause |
| --- | --- | --- | --- | --- | --- |
| UJ01 | A top-level class gets a Java class in its own file. | Model | CompilationUnit is available. Own-file isolation and file emission need additional evidence. | Place two classes in one file. | UMLClass |
| UJ02 | Preserve abstractness on the class. | Operator | Both isAbstract attributes exist. Need cross-model equality with an explicit target scope. | Drop abstract on an abstract class. | UMLClass |
| UJ03 | Nested types appear within their declaring class. | Model | No source classifier nesting for this case. | Move a nested class to package level. | UMLClass |
| UJ04 | Represent a class attribute by a Java field of its owner. | Direct | Bind an ownedAttribute pair and require a corresponding field on its class. No count or name. | Declare the field in the other class. | UMLAttribute |
| UJ05 | Use the attribute name for the field. | Operator | Both names exist. Existence of a field does not imply name equality. | Rename the field while keeping its trace. | UMLAttribute |
| UJ06 | The field's declared type represents the attribute's classifier, taking the element type for an array. | Model | A TypeReference spelling does not resolve a class declaration. Need a resolver and type comparison. | Bind Department to the wrong package. | UMLAttribute |
| UJ07 | Use an array for a multivalued attribute in the array mapping. | Operator | Source upper > 1 is supported. Need a target path to the type and a constraint on isArray. | Generate only a scalar. | UMLAttribute |
| UJ08 | Preserve the static modifier. | Operator | Both static flags exist. Need cross-model equality. | Turn a class-level field into an instance field. | UMLAttribute |
| UJ09 | Represent an ordinary operation by a method on its declaring type. | Direct | Conjoin class and interface clauses for ordinary operations. No name or return-type constraint. | Move the method to an unrelated interface. | UMLOperation |
| UJ10 | Use the return parameter's type as the method result. | Model | The source return parameter convention and resolved types need justification before comparison. | Use it only as a formal argument. | UMLOperation |
| UJ11 | Use void when the operation has no return parameter. | Model | Must specify whether missing returnType denotes void. Also needs absence. | Generate a value-returning method. | UMLOperation |
| UJ12 | Place each literal in its corresponding Java enum. | Direct | Require each traced constant in the corresponding enum. | Put the right constant in another enum. | UMLEnumeration |
| UJ13 | A class extends the Java representation of its UML superclass. | Model | Reified generalization needs more roles. Checking the actual superclass additionally requires name resolution. | Extend a different same-named class. | UMLGeneralization |
| UJ14 | The implementing class implements the corresponding Java interface. | Model | InterfaceRealization has two ends. A named target reference still needs resolution. | Implement a different interface of the same name. | UMLInterfaceRealization |

## Annotated Java → relational schema

| ID | Reading | Assessment | Reason | Distinguishing change | Source clause |
| --- | --- | --- | --- | --- | --- |
| JR01 | An explicit table name selects the entity's primary table. | Model | The Java fragment lacks table annotation arguments. Need an override and value comparison. | Use the class name despite a different table name. | §11.1.51 |
| JR02 | With no table name, use the entity name. | Model | Need entity-name resolution and a default when an annotation value is absent. | Ignore a distinct entity name and use the Java class name. | §11.1.51 |
| JR03 | An eligible unannotated basic instance field is persistent. | Scope | A field-to-column check works on a restricted plain-field population. General eligibility and lack of annotations are untested by that clause. | Skip a plain String field. | §§2.2, 2.10 |
| JR04 | A Java transient field or a field marked @Transient contributes no persistent mapping. | Operator | Requires a negative output obligation. The Java transient flag alone misses the annotation case. | Map a scratch field. Exercise each spelling separately. | §§2.2, 11.1.55 |
| JR05 | A basic field's column belongs to its entity's primary table in this fragment. | Scope | The owner clause works for preselected basic fields with primary-table traces. Cannot silently quantify over all fields. | Put an otherwise correct column in another table. | §11.1.9 |
| JR06 | With no column name override, the column uses the field name. | Model | Need raw column override absence and attribute equality. | Rename the column arbitrarily. | §11.1.9 |
| JR07 | An explicit column name overrides the field name. | Model | No column annotation argument in the Java fragment. Need precedence and name comparison. | Ignore the override. | §11.1.9 |
| JR08 | The column mapped from the identifier field is the primary key. | Model | No resolved identifier marker. Joining the key to its table and column also needs a larger target pattern. | Use a separate synthetic key and leave the mapped column ordinary. | §11.1.22 |
| JR09 | The referencing entity's table carries the foreign key. | Scope | JR09plus requires a supplied many-to-one marker and entity-table and field-FK traces. No such guard is generated in the baseline. | Place it on the referenced side. | §2.12.3.2 |
| JR10 | The join column refers to the mapped primary key of the entity selected by the relationship. | Model | A referencedTable string cannot identify the referenced key. Need resolved relationship endpoint and SQL key evidence. | Reference a same-named key in the wrong table. | §§2.12.3.2, 11.1.26 |
| JR11 | The default join name joins the relationship field name, an underscore and the referenced primary key column name. | Model | Need column overrides, resolved declaration and key mapping, plus string construction. | Use the Java identifier field name after its column has been renamed. | §§2.12.3.2, 11.1.26 |
| JR12 | A supplied join column name takes precedence over that default. | Model | Need the explicit join-column argument, precedence and name comparison. | Generate the default despite an override. | §11.1.26 |
| JR13 | Under the default mapping, the join column has the referenced key's type. | Model | Need a resolved referenced key and a type comparison in a fixed dialect. | Use text for a numeric key. Compare declared types within a fixed dialect. | §2.12.3.2 |
| JR14 | In the unquoted fragment, compare names as regular database identifiers. | Model | Identifier comparison depends on an explicit SQL dialect convention. | Reject an otherwise identical mapping solely because Employee is written EMPLOYEE. | §2.15 |
