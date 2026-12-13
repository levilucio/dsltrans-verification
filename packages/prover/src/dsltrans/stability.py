"""Proof conditions for the unique-resolution semantics (see docs/cutoff-repair.pdf)."""

from dataclasses import replace
from functools import lru_cache

from .model import AttrRef, LinkKind, MatchType, VarRef


def determined(source, producer, options):
    """Does the trace key functionally determine this whole source tuple?"""
    known = {xs[0] for xs in options if len(xs) == 1}
    # Functional associations in a valid input can determine remaining
    # variables, e.g. the unique container of a component node.
    while True:
        before = len(known)
        for link in producer.match_links:
            assoc = source.assoc_by_name[str(link.assoc_type)]
            if link.source in known and assoc.target_mult[1] == 1:
                known.add(link.target)
            if link.target in known and assoc.source_mult[1] == 1:
                known.add(link.source)
        if before == len(known):
            break
    return len(known) == len(producer.match_elements)


def _reader_issue(source, target, earlier, reader):
    for elem in reader.apply_elements:
        keys = {
            reader.match_element_by_id[b.match_element].class_type
            for b in reader.backward_links
            if b.apply_element == elem.id
        }
        if not keys:
            continue
        label = f"{reader.name}.{elem.name}"
        found = False
        only_unary = True
        for producer, fresh in earlier:
            if fresh.class_type not in target.get_subtypes(elem.class_type):
                continue
            # The runtime records cartesian traces from all matched objects.
            options = [
                [
                    m.id
                    for m in producer.match_elements
                    if source.get_subtypes(m.class_type) & source.get_subtypes(k)
                ]
                for k in keys
            ]
            if not all(options):
                continue
            # Reuse of an assigned attribute is a consistency check if the
            # same value was copied from the same unambiguous trace origin.
            initialized = {
                b.target.attribute: b.value for b in fresh.attribute_bindings
            }
            for binding in elem.attribute_bindings:
                origin = initialized.get(binding.target.attribute)
                value = binding.value
                if not isinstance(value, AttrRef) or not isinstance(origin, AttrRef):
                    return f"Uncertified reused attribute on {label}"
                links = [
                    reader.match_element_by_id[b.match_element]
                    for b in reader.backward_links
                    if b.apply_element == elem.id
                    and reader.match_element_by_id[b.match_element].name
                    == value.element
                ]
                if not links:
                    return f"Unkeyed attribute on {label}"
                names = [
                    m.name
                    for m in producer.match_elements
                    if source.get_subtypes(m.class_type)
                    & source.get_subtypes(links[0].class_type)
                ]
                if names != [origin.element] or origin.attribute != value.attribute:
                    return f"Different attribute origins on {label}"
            # All candidates for a unary source-only producer are fixed
            # by this key, even when several distinct rules compete.
            only_unary &= (
                len(producer.match_elements) == 1
                and not producer.match_links
                and not producer.backward_links
            )
            if found and not only_unary:
                return f"Multiple possible earlier creation sites for {label}"
            found = True
            if not determined(source, producer, options):
                return f"Traces do not determine the binding of {producer.name} for {label}"
    return None


def stable_projection(t):
    """Keep only readers with at most one possible resolution per key.

    Test against ALL sites in the original earlier layers, including sites
    omitted from the projection. Never include a same-layer site.
    """
    earlier, layers, issues = [], [], []
    for layer in t.layers:
        keep = []
        for rule in layer.rules:
            issue = _reader_issue(t.source_metamodel, t.target_metamodel, earlier, rule)
            if issue:
                issues.append(issue)
            else:
                keep.append(rule)
        layers.append(replace(layer, rules=tuple(keep)))
        earlier.extend(
            (rule, ae)
            for rule in layer.rules
            for ae in rule.apply_elements
            if ae.id not in rule.backward_link_apply_elements
        )
    return replace(t, layers=tuple(layers)), issues


def source_reads(t, prop):
    """Collect all source attributes on which firing/output can depend."""
    from .cutoff import _expr_walk

    reads = set()
    pre = prop.precondition
    exprs = [prop.postcondition.constraint]
    if pre:
        exprs.extend([pre.constraint, *(e.where_clause for e in pre.elements)])
    for rule in t.all_rules:
        exprs.append(rule.guard)
        exprs.extend(e.where_clause for e in rule.match_elements)
        if prop.postcondition.constraint is not None:
            exprs.extend(
                b.value for ae in rule.apply_elements for b in ae.attribute_bindings
            )
    for expr in exprs:
        for term in _expr_walk(expr):
            if isinstance(term, VarRef):
                raise TypeError("Object identifiers are observable")
            if isinstance(term, AttrRef):
                reads.add(term.attribute)
    return reads


def check_locality(t, prop):
    """Reject observable names, effects and non-local or ordered matches."""
    if len({r.name for r in t.all_rules}) != len(t.all_rules):
        raise ValueError("Duplicate rule names")
    for rule in t.all_rules:
        for ae in rule.apply_elements:
            if (
                prop.postcondition.constraint is not None
                and ae.id in rule.backward_link_apply_elements
                and ae.attribute_bindings
            ):
                raise ValueError("Attribute writes on reused targets")
        if any(e.match_type != MatchType.ANY for e in rule.match_elements):
            raise ValueError("Ordered match selection")
        if any(l.kind != LinkKind.DIRECT for l in rule.match_links):
            raise ValueError("Indirect match")
    if prop.precondition and any(
        e.match_type != MatchType.ANY for e in prop.precondition.elements
    ):
        raise ValueError("Ordered property match")
    return source_reads(t, prop)


def certified_source_bound(t, prop):
    """Upper bound on a valid source witness, or None without a certificate.

    Each retained object chooses its required neighbours in the original
    graph. Counting every such subtree separately overestimates sharing.
    """
    from .cutoff import check_fragment

    if not check_fragment(t, prop)[0]:
        return None
    try:
        check_locality(t, prop)
        if stable_projection(t)[1]:
            return None
        mm = t.source_metamodel
        active = set()

        @lru_cache(None)
        def cost(cls):
            if cls in active:
                raise ValueError("Cyclic mandatory closure")
            active.add(cls)
            total = 1
            for a in mm.associations:
                for start, end, lower in (
                    (a.source_class, a.target_class, a.target_mult[0]),
                    (a.target_class, a.source_class, a.source_mult[0]),
                ):
                    if lower and cls in mm.get_subtypes(start):
                        total += lower * worst(end)
            active.remove(cls)
            return total

        def worst(cls):
            return max(
                cost(c)
                for c in mm.get_subtypes(cls)
                if not mm.class_by_id[c].is_abstract
            )

        pre = (
            sum(worst(e.class_type) for e in prop.precondition.elements)
            if prop.precondition
            else 0
        )
        count = prop.cardinality
        if not count or count.mode == "atleast":
            return pre
        # Counting.lean: one support per node or link per violating copy.
        budget = 0
        for layer in t.layers:
            costs = [
                sum(worst(e.class_type) for e in r.match_elements)
                + len(r.backward_link_apply_elements) * budget
                for r in layer.rules
            ]
            budget = max([budget, *costs])
        q = prop.postcondition
        return pre + (count.threshold + 1) * (len(q.elements) + len(q.links)) * budget
    except (TypeError, ValueError, KeyError, RecursionError):
        return None
