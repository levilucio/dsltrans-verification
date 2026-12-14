"""Sufficient conditions for an impossible post-match (lean/DSLTrans/Absence.lean).

Every step uses all rules of the original program. No conclusion relies on
the success or failure of a guard, a backward lookup or a concrete sample.
"""

from collections import defaultdict, deque
from itertools import combinations


def analyze(t, prop, *, semantic=True):
    """Return an exclusion reason or the extra traces justified on every match."""
    p, q = prop.precondition, prop.postcondition
    src, dst = t.source_metamodel, t.target_metamodel
    inputs = {e.id: src.get_subtypes(e.class_type) for e in p.elements} if p else {}
    outputs = {e.id: dst.get_subtypes(e.class_type) for e in q.elements}
    rules = t.all_rules
    types = {
        r.name: {m.id: src.get_subtypes(m.class_type) for m in r.match_elements}
        for r in rules
    }
    sites = {
        x: [
            r
            for r in rules
            if any(
                e.class_type in cs and e.id not in r.backward_link_apply_elements
                for e in r.apply_elements
            )
        ]
        for x, cs in outputs.items()
    }
    emitters = defaultdict(list)
    for r in rules:
        for link in r.apply_links:
            emitters[link.assoc_type].append((r, link.source, link.target))

    options = {}

    def columns(r, i):
        key = (r.name, i)
        if key not in options:
            options[key] = [j for j, cs in types[r.name].items() if cs & inputs[i]]
        return options[key]

    def carries(r, left, right, x, i):
        # Both endpoints created together share the entire match tuple.
        if right in r.backward_link_apply_elements:
            return False
        if left not in r.backward_link_apply_elements:
            return True
        if not dst.get_subtypes(r.apply_element_by_id[left].class_type) & outputs[x]:
            return True  # Impossible emitter for this endpoint type.
        # A reused endpoint may have many origins. Its known origin must
        # coincide with a read key of the same type at *every* creator.
        return any(
            b.apply_element == left and types[r.name][b.match_element] <= inputs[i]
            for b in r.backward_links
        ) and all(len(columns(producer, i)) <= 1 for producer in sites[x])

    adjacent = defaultdict(list)
    for link in q.links:
        adjacent[link.source].append((link.target, link.assoc_type, False))
        adjacent[link.target].append((link.source, link.assoc_type, True))

    # Each fact is added at most once. A cycle cannot justify itself.
    known = defaultdict(set)
    work = deque(q.trace_links)
    while work:
        x, i = work.popleft()
        if i in known[x]:
            continue
        known[x].add(i)
        for y, rel, rev in adjacent[x]:
            if i not in known[y] and all(
                carries(r, b, a, x, i) if rev else carries(r, a, b, x, i)
                for r, a, b in emitters[rel]
            ):
                work.append((y, i))

    def requires(r, missing):
        return any(
            link.assoc_type == missing.assoc_type
            and columns(r, missing.source) == [link.source]
            and columns(r, missing.target) == [link.target]
            for link in r.match_links
        )

    def splits(r, first, second):
        return any(
            a.assoc_type == first.assoc_type
            and b.assoc_type == second.assoc_type
            and columns(r, first.source) == [a.source]
            and a.source == b.source
            and a.target != b.target
            for a in r.match_links
            for b in r.match_links
        )

    functional = (
        [
            edge
            for edge in p.links
            if src.assoc_by_name[str(edge.assoc_type)].target_mult[1] == 1
        ]
        if p
        else []
    )
    # For owner -- item, a given item has at most one owner. A producer
    # matching this same item and another endpoint must therefore use
    # the pre-match owner if it tests both associations on one variable.
    owned = (
        [
            edge
            for edge in p.links
            if src.assoc_by_name[str(edge.assoc_type)].source_mult[1] == 1
        ]
        if semantic and p and prop.without
        else []
    )

    def needs_owner(r, owner, missing):
        return any(
            a.assoc_type == owner.assoc_type
            and b.assoc_type == missing.assoc_type
            and a.source == b.source
            and columns(r, owner.target) == [a.target]
            and columns(r, missing.target) == [b.target]
            for a in r.match_links
            for b in r.match_links
        )

    for x, producers in sites.items():
        if not any(all(columns(r, i) for i in known[x]) for r in producers):
            return f"No producer of {x} supports all required traces", ()
        if semantic:
            # Distinct pre-variables cannot share a target if each fresh
            # site has just one possible origin of their common type.
            for i, j in combinations(sorted(known[x]), 2):
                if inputs[i] == inputs[j] and all(
                    len(columns(r, i)) <= 1 for r in producers
                ):
                    return f"Single origin of {x} excludes sharing by {i} and {j}", ()
        for link in prop.without:
            for owner in owned:
                if (
                    owner.source == link.source
                    and {owner.target, link.target} <= known[x]
                    and all(
                        needs_owner(r, owner, link)
                        for r in producers
                        if columns(r, owner.target) and columns(r, link.target)
                    )
                ):
                    return (
                        f"Unique owner via {owner.assoc_type} requires {link.assoc_type} at {x}",
                        (),
                    )
            if {link.source, link.target} <= known[x] and all(
                requires(r, link)
                for r in producers
                if columns(r, link.source) and columns(r, link.target)
            ):
                return (
                    f"Every eligible producer of {x} requires {link.assoc_type}({link.source}, {link.target})",
                    (),
                )
        for a, b in combinations(functional, 2):
            if (
                a.source == b.source
                and a.target == b.target
                and a.source in known[x]
                and all(splits(r, a, b) for r in producers if columns(r, a.source))
            ):
                return (
                    f"Every eligible producer of {x} needs distinct {a.assoc_type} and {b.assoc_type} endpoints",
                    (),
                )
    direct = set(q.trace_links)
    extra = tuple(
        sorted((x, i) for x in known for i in known[x] if (x, i) not in direct)
    )
    return None, extra
