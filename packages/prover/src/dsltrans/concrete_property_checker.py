from __future__ import annotations

from dataclasses import dataclass
from typing import Iterable

from .concrete_model import ConcreteModel, TraceLink
from .expr_runtime import RuntimeExprEvaluator
from .model import (
    ApplyElement,
    ApplyLink,
    CompositeProperty,
    ElementId,
    MatchElement,
    MatchLink,
    Metamodel,
    Property,
    Transformation,
)
from .properties import evaluate_composite_formula
from .runtime_engine import _build_expr_env, _is_instance_of


@dataclass(frozen=True)
class ConcretePropertyResult:
    property_id: str
    property_name: str
    status: str  # "holds" | "violated" | "precondition_never_matched" | "unexpectedly_holds"
    checked_pre_matches: int
    violating_pre_match: dict[str, str] | None = None
    message: str | None = None  # Human-readable explanation


def _candidate_ids(mm: Metamodel, model: ConcreteModel, class_name: str) -> list[str]:
    out: list[str] = []
    for node_id, node in model.nodes.items():
        if _is_instance_of(mm, node.class_name, class_name):
            out.append(node_id)
    out.sort()
    return out


def _links_hold(
    model: ConcreteModel,
    links: Iterable[MatchLink | ApplyLink],
    binding: dict[ElementId, str],
) -> bool:
    for link in links:
        src = binding.get(link.source)
        tgt = binding.get(link.target)
        if src is None or tgt is None:
            return False
        if isinstance(link, MatchLink) and link.kind.name == "INDIRECT":
            raise NotImplementedError(
                f"Indirect property links are not supported by the concrete property checker: {link.name}"
            )
        if not model.has_edge(str(link.assoc_type), src, tgt):
            return False
    return True


def _find_bindings(
    mm: Metamodel,
    model: ConcreteModel,
    elements: tuple[MatchElement | ApplyElement, ...],
    links: tuple[MatchLink | ApplyLink, ...],
    constraint_expr,
    *,
    allowed=None,
    first_only=False,
    count_root=None,
    limit=None,
    reorder=False,
) -> list[dict[ElementId, str]]:
    if count_root is not None:
        # Keep one representative per root, even if auxiliaries have many matches.
        elements = tuple(sorted(elements, key=lambda e: e.id != count_root))
        if not elements or elements[0].id != count_root:
            raise ValueError("Undeclared count root")
    seen_roots = set()
    per_element_candidates: list[list[str]] = []
    ids = [e.id for e in elements]
    for e in elements:
        candidates = _candidate_ids(mm, model, str(e.class_type))
        if allowed is not None and e.id in allowed:
            candidates = [node for node in candidates if node in allowed[e.id]]
        per_element_candidates.append(candidates)
    if any(len(cands) == 0 for cands in per_element_candidates):
        return []

    out: list[dict[ElementId, str]] = []
    # Extend partial injections in declaration order. Check an edge as
    # soon as both endpoints are bound, before expanding the remaining graph.
    positions = {key: i for i, key in enumerate(ids)}
    ready = [[] for _ in ids]
    for link in links:
        if link.source not in positions or link.target not in positions:
            return []
        ready[max(positions[link.source], positions[link.target])].append(link)

    def visit(i, partial, used):
        if i == len(ids):
            yield dict(partial)
            return
        for node in per_element_candidates[i]:
            if count_root is not None and i and partial[count_root] in seen_roots:
                break
            if node in used:
                continue
            partial[ids[i]] = node
            if _links_hold(model, ready[i], partial):
                used.add(node)
                yield from visit(i + 1, partial, used)
                used.remove(node)
            del partial[ids[i]]

    # For larger structural contracts, join on the smallest remaining domain
    # rather than permuting every node of one type before checking its links.
    # This enumerates the same injections. No candidate survives a missing edge.
    def indexed():
        from collections import defaultdict

        forward, reverse = defaultdict(set), defaultdict(set)
        for edge in model.edges:
            forward[edge.assoc_name, edge.source_id].add(edge.target_id)
            reverse[edge.assoc_name, edge.target_id].add(edge.source_id)
        adjacent = defaultdict(list)
        for l in links:
            adjacent[l.source].append((l.target, str(l.assoc_type), forward))
            adjacent[l.target].append((l.source, str(l.assoc_type), reverse))

        def extend(domains, partial):
            if not domains:
                yield dict(partial)
                return
            key = count_root if not partial and count_root else min(domains, key=lambda x: len(domains[x]))
            for node in sorted(domains[key]):
                if count_root and partial and partial[count_root] in seen_roots:
                    break
                remaining = {i: d - {node} for i, d in domains.items() if i != key}
                for other, assoc, index in adjacent[key]:
                    if other in remaining:
                        remaining[other] &= index[assoc, node]
                    elif other == key and node not in index[assoc, node]:
                        break
                else:
                    if all(remaining.values()):
                        partial[key] = node
                        yield from extend(remaining, partial)
                        del partial[key]

        yield from extend(dict(zip(ids, map(set, per_element_candidates))), {})

    use_index = (reorder and len(ids) >= 6 and links and
                 all(not isinstance(link, MatchLink) or link.kind.name == "DIRECT" for link in links))
    for binding in (indexed() if use_index else visit(0, {}, set())):
        names = {e.id: e.name for e in elements}
        env = _build_expr_env(mm, model, binding, names)
        evaluator = RuntimeExprEvaluator(env=env)

        # Per-element where clauses (only present on MatchElement).
        keep = True
        for e in elements:
            where_clause = getattr(e, "where_clause", None)
            if where_clause is not None and not bool(evaluator.eval(where_clause)):
                keep = False
                break
        if not keep:
            continue

        if constraint_expr is not None and not bool(evaluator.eval(constraint_expr)):
            continue
        if count_root is not None:
            seen_roots.add(binding[count_root])
        out.append(binding)
        if first_only or (limit is not None and len(out) >= limit):
            break
    return out


def _is_expected_violated(prop: Property) -> bool:
    """True if this property is expected to be violated (e.g. ShouldFail diagnostic)."""
    return not prop.extended and "ShouldFail" in prop.name


def check_property_concrete(
    transformation: Transformation,
    source_model: ConcreteModel,
    target_model: ConcreteModel,
    traces: Iterable[TraceLink],
    prop: Property,
) -> ConcretePropertyResult:
    pre = prop.precondition
    if pre is None:
        pre_bindings = [dict()]
    else:
        pre_bindings = _find_bindings(
            transformation.source_metamodel,
            source_model,
            pre.elements,
            pre.links,
            pre.constraint,
            reorder=prop.extended,
        )

    if prop.without:
        pre_bindings = [
            b for b in pre_bindings
            if not any(source_model.has_edge(str(l.assoc_type), b[l.source], b[l.target])
                       for l in prop.without)
        ]
    if len(pre_bindings) == 0:
        return ConcretePropertyResult(
            property_id=prop.id,
            property_name=prop.name,
            status="precondition_never_matched",
            checked_pre_matches=0,
            message="precondition pattern never found in input model",
        )

    traced = {}
    for link in traces:
        traced.setdefault(link.source_id, set()).add(link.target_id)
    post = prop.postcondition
    expected_violated = _is_expected_violated(prop)
    # A post witness needs all incoming traces. Restrict its candidate nodes
    # before search, so repeated classes do not yield a Cartesian product.
    shared_witness = None
    for pre_binding in pre_bindings:
        if shared_witness is None:
            allowed = {}
            for tgt, src in post.trace_links:
                targets = traced.get(pre_binding.get(src), set())
                allowed[tgt] = allowed[tgt] & targets if tgt in allowed else targets
            count = prop.cardinality
            cap = (count.threshold + 1 if count.mode != "atleast" else max(1, count.threshold)) if count else 1
            matches = _find_bindings(
                transformation.target_metamodel,
                target_model,
                post.elements,
                post.links,
                post.constraint,
                allowed=allowed,
                count_root=count.root if count else None,
                limit=cap,
                reorder=prop.extended,
            )
            witnessed = count.accepts(len(matches)) if count else bool(matches)
            if not post.trace_links:
                shared_witness = witnessed
        else:
            witnessed = shared_witness

        if expected_violated:
            # Post must NEVER be found. If witnessed → transformation bug.
            if witnessed:
                rendered = {str(k): v for k, v in pre_binding.items()}
                return ConcretePropertyResult(
                    property_id=prop.id,
                    property_name=prop.name,
                    status="unexpectedly_holds",
                    checked_pre_matches=len(pre_bindings),
                    violating_pre_match=rendered,
                    message="expected violated but postcondition matched; transformation may have produced incorrect output",
                )
        else:
            # Normal property: post must be found for every pre-match.
            if not witnessed:
                rendered = {str(k): v for k, v in pre_binding.items()}
                return ConcretePropertyResult(
                    property_id=prop.id,
                    property_name=prop.name,
                    status="violated",
                    checked_pre_matches=len(pre_bindings),
                    violating_pre_match=rendered,
                    message=(f"{count.mode} {count.threshold} failed, found "
                             f"{'at least ' if len(matches) == cap else ''}{len(matches)}"
                             if count else "violated"),
                )

    return ConcretePropertyResult(
        property_id=prop.id,
        property_name=prop.name,
        status="violated" if expected_violated else "holds",
        checked_pre_matches=len(pre_bindings),
    )


def check_properties_concrete(
    transformation: Transformation,
    source_model: ConcreteModel,
    target_model: ConcreteModel,
    traces: Iterable[TraceLink],
    properties: tuple[Property | CompositeProperty, ...],
) -> list[ConcretePropertyResult]:
    atomic_results: dict[str, bool] = {}
    out: list[ConcretePropertyResult] = []

    for p in properties:
        if isinstance(p, Property):
            res = check_property_concrete(transformation, source_model, target_model, traces, p)
            out.append(res)
            # For composite formula: "holds" (normal) or "violated" (ShouldFail) = positive outcome
            atomic_results[p.id] = (
                res.status == "holds"
                or (res.status == "violated" and _is_expected_violated(p))
            )

    for p in properties:
        if isinstance(p, CompositeProperty):
            holds = evaluate_composite_formula(p.formula, atomic_results)
            out.append(
                ConcretePropertyResult(
                    property_id=p.id,
                    property_name=p.name,
                    status="holds" if holds else "violated",
                    checked_pre_matches=0,
                )
            )

    return out
