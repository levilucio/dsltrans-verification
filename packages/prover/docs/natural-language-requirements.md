# From domain language to DSLTrans properties

**Research question.** How much of a domain expert's English requirement about a translation can we capture with a composition of DSLTrans properties? How can we show the expert what the formalization leaves open?

This design note proposes a way to investigate that question before extending the property language. The BPMN example is a candidate for verification. The diagrams illustrate review cases. They are not outputs of a prover run.

## Start with the Petri net expert's words

> The translation shall preserve alternative paths between exclusive gateways as independent firing alternatives in the resulting Petri net, without introducing additional synchronization requirements.

What should count as preserving an alternative? Would it be enough for the same markings to remain reachable? Must the two paths remain identifiable? Would an extra input place be acceptable?

An expert can answer these questions by inspecting small nets. Consider the special case of two **distinct, direct** sequence flows from one exclusive gateway to another. Longer paths remain outside this example.

```mermaid
flowchart LR
    A{"XOR A"} -->|"Flow 1"| B{"XOR B"}
    A -->|"Flow 2"| B
```

### Candidate A · Two alternatives

```mermaid
flowchart LR
    P1((P1)) --> T1["T1"] --> P2((P2))
    P1 --> T2["T2"] --> P2
    style T1 fill:#263746,color:#fff
    style T2 fill:#263746,color:#fff
```

### Candidate B · One alternative after merging

```mermaid
flowchart LR
    P1((P1)) --> T["T"] --> P2((P2))
    style T fill:#263746,color:#fff
```

### Candidate C · An extra input to the second transition

```mermaid
flowchart LR
    P1((P1)) --> T1["T1"] --> P2((P2))
    P1 --> T2["T2"] --> P2
    P3((P3)) --> T2
    style T1 fill:#263746,color:#fff
    style T2 fill:#263746,color:#fff
    style P3 fill:#ffe4b8,stroke:#b45309,color:#111
```

| Question for the expert | What the answer decides |
| --- | --- |
| Would B be acceptable if it reached the same markings as A? | Whether the identities of the two flows must survive translation. |
| In C, put one token in P1 and none in P3. Should T2 still be enabled? | Whether the requirement excludes additional input places. With ordinary unit arcs, T2 in C is disabled. |
| Would an extra output place on T2 be acceptable? | Whether the restriction concerns synchronization alone or also forbids additional effects. |

In A, one token in P1 enables either transition under ordinary unit-arc semantics. Firing one consumes the token. The transitions compete for it. Calling them *independent* could misleadingly suggest concurrency. Ask the expert to resolve this before translating the phrase.

## A controlled English reading

> Whenever two distinct sequence flows run directly from the same exclusive gateway to a second, distinct exclusive gateway, the resulting net shall represent each gateway by exactly one place and each flow by exactly one transition.
>
> The places shall be distinct, and the transitions shall be distinct. Both transitions shall have the first place as an input place and the second as an output place. Neither transition shall consume from the second place or produce into the first.

With P1 and P2 representing the gateways and T1 and T2 representing the flows, this reading accepts A and C and rejects B. It leaves part of the original request about synchronization open. The next step is to make that gap visible.

### Eight obligations with one shared scope

For each qualifying source fragment, bind gateways $g_1,g_2$ and flows $f_1,f_2$ once. Both flows have source $g_1$ and target $g_2$. Write $\tau_C(x)$ for the set of target objects of type $C$ corresponding to $x$. Let $p_i$ and $t_i$ denote the unique places and transitions required below. Use $\operatorname{pre}(t)$ and $\operatorname{post}(t)$ for the sets of input and output places.

| ID | Domain requirement | Pattern and formal obligation |
| --- | --- | --- |
| P1 | Each gateway has exactly one place. | Exact count $\lvert\tau_{\mathrm{Place}}(g_i)\rvert=1$ |
| P2 | The places are distinct. | Identity $p_1\ne p_2$ |
| P3 | Each flow has exactly one transition. | Exact count $\lvert\tau_{\mathrm{Transition}}(f_i)\rvert=1$ |
| P4 | The transitions are distinct. | Identity $t_1\ne t_2$ |
| P5 | Both transitions consume from the first place. | Required connection $p_1\in\operatorname{pre}(t_i)$ |
| P6 | Both transitions produce into the second place. | Required connection $p_2\in\operatorname{post}(t_i)$ |
| P7 | Neither consumes from the second place. | Forbidden connection $p_2\notin\operatorname{pre}(t_i)$ |
| P8 | Neither produces into the first place. | Forbidden connection $p_1\notin\operatorname{post}(t_i)$ |

Here $i$ ranges over 1 and 2. P1 and P3 alone would allow two source objects to share one representative. P2 and P4 exclude that possibility. The eight obligations describe meaning. A compiler may group several into one joint graph pattern.

### The effect of one word

Compare “has P1 as an input place” with “has **only** P1 as an input place”. Set membership becomes set equality.

$$
p_1\in\operatorname{pre}(t_i)
\qquad\longrightarrow\qquad
\operatorname{pre}(t_i)=\{p_1\}
$$

The stronger input condition rejects C. If the expert also excludes other outputs, require $\operatorname{post}(t_i)=\{p_2\}$ separately. Neither equality rules out parallel arcs or non-unit arc weights in a richer net formalism. Counting incident places and counting arcs are different requirements.

## How this maps to the repository

The [BPMN-to-Petri-net example](../examples/bpmn2petri_concrete.dslt) contains `ExclusiveGateway2Place` and `SequenceFlow_PlaceToPlace`. The latter creates a transition and two arc objects, reusing places through backward links. The proposed compilation has four steps.

1. Bind the two gateways and flows with `sourceRef` and `targetRef`. Retain the same source scope in each obligation.
2. Use `exactly 1` on the designated place or transition for P1 and P3. State which traces count as correspondence. DSLTrans traces every fresh object to every matched source object, so a trace alone may be too broad for a domain role.
3. Require a joint injective target match for P2 and P4–P6. In this metamodel each input arc uses `inputPlace` and `outputTransition`. Each output arc uses `inputTransition` and `outputPlace`. Keep the two places shared across both paths.
4. For P7–P8, forbid the corresponding reversed arc patterns using `absent`. To express **only**, additionally exclude any other input or output place at the selected transition. Do not restrict the counted neighbours to those already traced to the two gateways. That would miss the extra place labelled P3 in candidate C.

**Check non-vacuity before claiming a proof.** The current example declares mandatory containment of flow nodes by both `Process` and `SubProcess` through `flowNodes` and `subFlowNodes`. The analogous pair for sequence flows is `sequenceFlows` and `subSequenceFlows`. The [certificate validator](../src/dsltrans/certificates.py) enforces both lower bounds and rejects a second containment parent. Under those checks the proposed source fragment has no legal instance. Resolve the intended alternative ownership and exhibit a legal input that activates the precondition before using this as a benchmark. No metamodel change is made here.

## What kind of claim are we proving?

| Claim | Example | Evidence needed |
| --- | --- | --- |
| Translation structure | The output contains two distinct transitions with the required connections. | A property of the source model, target model and correspondence relation. |
| Behaviour of the represented system | A particular transition can eventually fire. | A marking, firing semantics and a behavioural argument. |
| Semantic preservation | The translation preserves the observable choices of the BPMN process. | Interpretations of both languages and a stated relation between their behaviours. |

The same distinction applies to [university access records](../examples/absence/README.md). “Only enrolled students receive access” can mean that the transformation emits no matching access record without an enrollment link. Runtime access control and later revocation require separate evidence.

## When can we compose proofs?

For a simpler worked decomposition, fix a student and course. Let $E$ mean enrollment, $D$ mean membership in the course's department and $n$ count matching target access records. The reading “exactly one if both conditions hold, otherwise none” is equivalent to

$$
(E\land D\Rightarrow n=1)\ \land\
(\neg E\Rightarrow n=0)\ \land\
(\neg D\Rightarrow n=0).
$$

If both conditions hold, the first clause fixes the count. Otherwise at least one of the last two fixes it. The converse follows by the same cases. Each clause must count the same kind of record for the same pair. The source schema must also justify how the department is identified.

Two common ways to lose meaning during decomposition are worth testing explicitly.

- **Scope of alternatives.** “Every flow has representation A or B” permits a mixture. Combining “all flows have A” and “all flows have B” with a global OR rejects that mixture.
- **Identity of witnesses.** A transition with the required input and another with the required output do not establish that one transition connects the two places. Preserve shared witnesses in a single match or justify their identity by uniqueness.

## A research programme for measuring coverage

Use three levels of language. Ask the expert for unrestricted domain English. Present a controlled paraphrase and distinguishing examples for review. Compile the accepted reading into generic patterns for existence, counts, identity, required and forbidden relationships, exceptions and alternatives. AI can propose interpretations. The pattern definitions should give each accepted reading explicit semantics and a reproducible translation.

For a reviewed interpretation $R$ and a composition $F$ of formal properties over the same admissible models, check both implications.

| Result | Meaning for the reviewer |
| --- | --- |
| Both implications hold | Exact coverage of the agreed interpretation. |
| Only $R\Rightarrow F$ holds | The formalization is weaker. Seek an unwanted translation it permits. |
| Only $F\Rightarrow R$ holds | The formalization is stronger. Seek an acceptable translation it rejects. |
| Both implications fail | The readings are incomparable. Show one example in each direction. |
| A needed check is inconclusive | Report the unresolved direction and any established result separately. |

A counterexample to the **formalization** separates $R$ and $F$. A counterexample to the **transformation** shows that a particular implementation violates $F$. Neither by itself tells us what the author intended.

A first study could collect 100–150 requirements across several transformations before consulting the prover's limitations. For each sentence, record the accepted reading, alternative interpretations, assumptions about correspondence, property composition, uncovered clauses, non-vacuous examples and solver verdicts. Remove one obligation at a time and look for newly admitted translations. Use the resulting gaps to prioritize extensions to the logic. Report interpretation agreement, logical coverage and verification outcomes separately instead of collapsing them into a single confidence score.

Related experiments cover [positive graph requirements](../examples/requirements/README.md), [counting](../examples/counting/README.md) and [absence](../examples/absence/README.md).
