# Hosted editor probes · 31 December 2026

Use the [editor](https://controlled-language-editor.rexfordasamoah51.workers.dev/) Models pane to set the source and target. Paste just the matching sentence column from [sentences.tsv](sentences.tsv) under **With names**. The clauses below were tested in groups. Compile and inspect the generated traces and directions. Successful clauses can coexist with diagnostics on other lines. The local script replays successful forms, not editor diagnostics.

## Petri and Chart

Use both metamodels preceding the transformation in [the example](../../examples/pn2sc_init_concrete.dslt). The five PN rows together produced five properties. The successful containment row is only a positive statement. The editor rejected these stronger spellings at OrState and only respectively.

```text
Every Place p becomes exactly one OrState o.
Every Place p becomes Basic b, linked from OrState of p by contains only.
```

Under **New form**, the first two compiled and the last two reported two choices named next, even with the link name specified.

```text
Every Place becomes a Basic.
Every Transition becomes a HyperEdge.
Every Place with a Transition through inputArc becomes an OrState with that Transition's HyperEdge through next.
Every Transition with a Place through outputArc becomes a HyperEdge with that Place's OrState through next.
```

Both target classes specialize State. Both forward and inverse navigation along next are well typed. Naming the association alone leaves its direction open. The explicit *linked from* wording fixes this without any new dictionary fact.

## UML and Java

The first four UJ rows produced four properties. The following mixed probe produced only the guarded field property on its final line. These are concrete syntax failures for the attempted spellings. They do not prove that no alternate wording exists.

```text
Every Class c becomes exactly one ClassDeclaration d.
Every Class c becomes ClassDeclaration d where isAbstract == c.isAbstract.
Every Property p becomes FieldDeclaration f with name == p.name.
Every Property p where upper > 1 becomes FieldDeclaration f.
```

The live declarations were reduced to the relevant types and links. The offline binder reads the full declarations.

```text
metamodel UMLConcrete {
 abstract class Classifier { name: String }
 class Class extends Classifier { isAbstract: Bool }
 class Interface extends Classifier {}
 class Enumeration extends Classifier {}
 abstract class Feature { name: String isStatic: Bool }
 class Property extends Feature { upper: Int }
 class Operation extends Feature {}
 class EnumerationLiteral { name: String }
 containment assoc ownedAttribute: Class[1] -- Property[0..*]
 containment assoc ownedOperation: Class[1] -- Operation[0..*]
 containment assoc interfaceOperation: Interface[1] -- Operation[0..*]
 containment assoc ownedLiteral: Enumeration[1] -- EnumerationLiteral[0..*]
}
metamodel JavaASTConcrete {
 abstract class TypeDeclaration { name: String }
 class ClassDeclaration extends TypeDeclaration { isAbstract: Bool }
 class InterfaceDeclaration extends TypeDeclaration {}
 class EnumDeclaration extends TypeDeclaration {}
 abstract class BodyDeclaration {}
 class FieldDeclaration extends BodyDeclaration { name: String isStatic: Bool isTransient: Bool }
 class MethodDeclaration extends BodyDeclaration { name: String }
 class EnumConstant { name: String }
 containment assoc bodyDeclarations: TypeDeclaration[1] -- BodyDeclaration[0..*]
 containment assoc enumConstants: EnumDeclaration[1] -- EnumConstant[0..*]
}
```

## Java and relational schema

Both JR05 variants compiled with these declarations. JR09plus failed on an unknown attribute.

```text
metamodel JavaASTConcrete {
 abstract class TypeDeclaration { name: String }
 class ClassDeclaration extends TypeDeclaration {}
 abstract class BodyDeclaration {}
 class FieldDeclaration extends BodyDeclaration { name: String isStatic: Bool isTransient: Bool }
 containment assoc bodyDeclarations: TypeDeclaration[1] -- BodyDeclaration[0..*]
}
metamodel RelationalDB {
 class Table { name: String }
 class Column { name: String type: String }
 class ForeignKey { name: String referencedTable: String }
 containment assoc columns: Table[1] -- Column[0..*]
 containment assoc foreignKeys: Table[1] -- ForeignKey[0..*]
}
```

Adding `hasManyToOne: Bool hasTransient: Bool` to FieldDeclaration made JR09plus compile. The guard checks a fact supplied by the experiment. This compound spelling was rejected at the first *and*.

```text
Every FieldDeclaration f where isTransient == false and hasTransient == false and hasManyToOne == false and isStatic == false, linked from ClassDeclaration c by bodyDeclarations, becomes Column col, linked from Table of c by columns.
```
