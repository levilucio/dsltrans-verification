# How far do generated dictionaries take a controlled requirements language?

31 December 2026 · [Theory and discussion](../Structural-Dictionaries-and-Decomposition.md) · [Reading-by-reading assessment](readings.md) · [Run log](controls.txt)

**A mechanical dictionary was enough to state positive, trace-linked structural requirements in all three settings once the population was fixed.** The most useful distinction was between *which objects count* and *what must hold for them*. The Petri net example needs a broader count. The Java example needs a new operator over facts already in the dictionary. The SQL example needs information about annotation meaning and type resolution.

## Evidence and limits

We took 42 working readings from the December 14 catalogue and attempted controlled formulations. These are related readings, including stronger alternatives and several stages of one transformation. This was an exploratory exercise on known domains. It gives a lower bound for the tested fragment, not a population coverage estimate or an evaluation of free English.

| Transformation | Direct | Needs scope or additional guard | Missing operator | Missing observation or policy | Later stage | Total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Petri net → Statechart | 4 | 0 | 2 | 2 | 6 | 14 |
| UML → Java | 3 | 0 | 4 | 7 | 0 | 14 |
| Annotated Java → relational schema | 0 | 3 | 1 | 10 | 0 | 14 |
| All readings | 7 | 3 | 7 | 19 | 6 | 42 |

These are manual classifications by the first practical obstacle, with supporting and secondary reasons in [readings.md](readings.md). **Direct** means we found and executed an encoding of the stated reading under the documented trace convention. Each of the seven has a positive and a negative fixture. No exhaustive grammar search was performed. A weaker sentence, a restricted population or an extra annotation fact earns no direct credit. In particular 0/14 for Java → SQL does not mean the grammar cannot express structural mappings.

Three kinds of evidence should be kept separate.

1. **Live compilation.** We entered the [named clauses](sentences.tsv) in [Rexford Asamoah's editor](https://controlled-language-editor.rexfordasamoah51.workers.dev/) using *With names*. We used the complete PN metamodels and selected class, inheritance, attribute and association declarations for UML, Java and the relational schema. The editor consumes metamodels directly. It did not import the JSON dictionaries. [Editor probes](editor.md) record the inputs, the shorter wording and the rejected variants.
2. **Local replay.** [study.py](study.py) binds the 13 successful named clauses to dictionaries generated from the full model declarations, including one explicitly enriched variant. It implements only the tested syntax and normalizes variable and property names. The DSLTrans parser reads its output. A small concrete evaluator checks injective matches, direct links, guards and traces, plus the separate count and absence controls. This is an independent replay of observed patterns. Neither the hosted compiler nor Z3 runs inside the script.
3. **Manual interpretation.** We supplied the controlled wording, relation directions, classes, correspondence roles and review of the property meanings. A trace of the chosen type stands for correspondence in these tests. The editor and the generator cannot establish this business convention. A DSLTrans creation can trace to every element matched by its rule.

## Structural dictionaries

| Generated dictionary | Classes including abstract | Declared attributes | Associations |
| --- | ---: | ---: | ---: |
| [Petri](generated/Petri.json) | 3 | 0 | 4 |
| [Chart](generated/Chart.json) | 4 | 0 | 2 |
| [UMLConcrete](generated/UMLConcrete.json) | 21 | 28 | 19 |
| [JavaASTConcrete](generated/JavaASTConcrete.json) | 24 | 36 | 18 |
| [RelationalDB](generated/RelationalDB.json) | 8 | 9 | 9 |

The same Java dictionary is reused in both directions. Each entry records its concrete subtype extent and inherited attributes with their declaration sites. Each association contributes two navigations. The bounds apply at the destination of that navigation, with null for an unbounded upper limit. The containment flag describes the original association. The reverse navigation goes to the parent. Bounds are declarations, not proof of target conformance.

The generator consumes DSLTrans metamodel objects only. It never consults transformation rules, the earlier hand-written dictionaries, example outputs or a language model. A control renamed the domain classes, associations and attributes and the matching words in the sentences. All 13 clauses produced the same local blocks after undoing the renaming. This tests the binder once names are supplied. It says nothing about guessing an intended role from opaque identifiers.

## Experiment 1 · Petri net initialization

[Transformation](../../examples/pn2sc_init_concrete.dslt) · [Positive contracts](generated/PN.dslt) · [Separate five-property expansion](generated/P3.dslt)

PN01 and PN04 require a representative to exist. Removing the relevant trace makes each check fail. PN07 and PN08 preserve directed arcs under the chosen OR and hyperedge correspondences. For example, the following binds the two endpoints in one postcondition.

> Every Transition t, linked from Place p by inputArc, becomes HyperEdge h, linked from OrState of p by next.

Take two places and one transition. Four possible source arcs yield 16 input nets. Execute each net, keep its objects and traces, then enumerate all 16 subsets of the four possible corresponding directed target links. All 16 original executions had exactly the expected links.

| Check on the 256 pairs | Accepted | Why |
| --- | ---: | --- |
| Positive preservation in both directions of flow | 81 | Each potential arc can be absent on both sides, present only in the target or present on both sides. |
| Also require no additional connections in scope | 16 | Only equal pairs remain. The extra checks are [CDSE10 and CDSE11](../patterns/results/pn2sc_init.dslt). |

The 65 extra pairs are legitimate under the positive reading. An author must decide whether to forbid them. This is an instance where adding two properties **changes** the requirement. It is not a semantics-preserving split of PN07 and PN08.

For containment, the editor can link both the basic state and its OR container back to one place. Adding a hyperedge inside that OR state preserves the positive statement in all 16 runs. The separate CDSE P3 template instantiates *own* and *only* using the author-selected roles Place, OrState, Basic and contains. Its broad population comes mechanically from the declared State endpoint. The five property ASTs match the existing reference exactly. CDSE5 alone rejects each extra child. This is an instance where five obligations **implement** a deliberately selected stronger reading.

## Experiment 2 · UML members and Java fields

[Transformation](../../examples/uml2java_concrete.dslt) · [Contracts](generated/UJ.dslt)

UJ04 and UJ12 bind the owner of each field and enum constant. UJ09 uses two sentences because this source metamodel has distinct class and interface operation associations. Both must hold. The split is valid for this reading because it quantifies over both categories independently. Nothing requires a shared method object between those categories.

For upper bounds 1, 2 and 3 we ran a model with two classes, an interface, an enumeration, operations and association ends. All four owner clauses held on all three executions. Moving a field or method to a different owner or removing the enum membership broke the relevant clause in all 12 trials. The mutations test the property in isolation. Some also violate target multiplicities.

- **Attributes.** Changing a class's abstractness, a field's name or a field's static flag left every owner check true in all nine trials. The generator already exposes the six attribute endpoints. A separate experimental copy check, requiring a witness and equality for every representative of the selected type, detected all nine. This is a concrete test of a proposed operator outside the live grammar.
- **Multiplicity.** The editor accepted a source guard on upper bound. The resulting property requires a field, without requiring an array. At bounds 2 and 3 both a scalar and an array were produced. Even removing the array trace leaves the guarded existence check true. The JDK rejected both duplicate field projections. A temporary guard on the scalar rule removed the duplicate in these fixtures. No transformation was changed.
- **Resolution.** The JDK resolved two occurrences spelled Department to distinct declarations, depending on the import. Comparing spellings is inadequate for a requirement about declaration identity.

## Experiment 3 · Java fields and SQL tables

[Baseline clauses](generated/JR.dslt) · [With an annotation marker](generated/JRplus.dslt)

The repository's [class diagram example](../../examples/class2relational_concrete.dslt) supplies the RelationalDB target vocabulary only. It does not transform Java. We compiled a Java fixture with local marker annotations and read field facts by reflection. We inspected four SQLite schemas with PRAGMA, varying foreign key ownership and destination independently. Explicit fixture traces relate the two classes to T1 and T2, code fields to id columns and the relationship field to the FK regardless of its placement. These are partial structural projections. The experiment does not run a persistence provider or assume the entire SQLite schema conforms to the repository's finite relational model.

The unqualified field clause succeeds on plain fields and catches a moved column. On mixed fields it demands columns even for excluded fields. A guard on Java's transient modifier still misses the separate annotation. Supplying a resolved many-to-one flag enables the FK-owner sentence without teaching the template a naming policy.

| FK on | References | Enriched owner clause | Independent endpoint check |
| --- | --- | --- | --- |
| T1 | T1 | Pass | Fail |
| T1 | T2 | Pass | Pass |
| T2 | T1 | Fail | Fail |
| T2 | T2 | Fail | Pass |

A check that the FK is on the correct table cannot establish which table it references. In this small example the endpoint check uses the reflected declaration and a stipulated class-to-table map. JR10 also needs key identity in the general case. A separate SQLite control shows how an additional FK can change insert behaviour even when the intended FK exists.

## Reproduce

Run from the repository root with Python 3.12 and a JDK 21 exposing the jdk.compiler module. The script uses the repository parser and concrete runtime and the Python standard library. The source baseline was [c3cd031](https://github.com/levilucio/dsltrans-verification/tree/c3cd03126f55cb97aecb0a705dbca46e875b030e).

```bash
cd packages/prover/research/structural
python study.py --controls
python study.py --extract ../../examples/pn2sc_init_concrete.dslt
```

The first command regenerates the JSON and DSLTrans blocks and runs the assertions and earlier JDK/SQLite controls. The second prints structural dictionaries for a supplied DSLTrans specification. [fixtures.py](fixtures.py) contains the concrete fixtures. The live editor step is manual and may change with later releases.

## What to try next

Start with explicit direction and add a typed value-copy template with a visible choice of target scope. Then let an author choose positive preservation or exact incidence and compare the distinguishing outputs. Keep correspondence choices and language-specific observations separate. Test transfer on independently supplied requirements for an unseen language before drawing general conclusions about coverage.

The source readings follow the [TTC Petri net case](https://arxiv.org/abs/1312.0342), the [StarUML Java generator documentation](https://github.com/staruml/staruml-java/blob/master/README.md) and [Jakarta Persistence 3.2](https://jakarta.ee/specifications/persistence/3.2/jakarta-persistence-spec-3.2). The December catalogue paraphrased these sources and proposed the example boundaries. The results here concern those readings, not conformance to the full specifications.
