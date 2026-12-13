"""Independent validation of positive contracts on the original transformation.

A successful check of every typed, valued pre-pattern suffices for HOLDS.
A failed check on a partial graph is never evidence of VIOLATED by itself.
"""

from collections import Counter, defaultdict
from dataclasses import dataclass, replace
from itertools import product
from math import prod

from .concrete_model import ConcreteModel
from .concrete_property_checker import _find_bindings, check_property_concrete
from .cutoff import check_fragment
from .runtime_engine import execute_transformation
from .stability import check_locality, stable_projection

MAX_CASES = 4096
MAX_PROBE_NODES = 64
MAX_MATCHES = 100000


@dataclass(frozen=True)
class Certificate:
    result: str
    message: str
    witness: dict | None = None

    @property
    def complete(self):
        return self.result != "UNKNOWN"


def _attrs(mm, cls):
    seen = set()
    while cls is not None:
        c = mm.class_by_id[cls]
        for attr in c.attributes:
            if attr.name not in seen:
                yield attr
                seen.add(attr.name)
        cls = c.parent


def _domain(mm, attr):
    if attr.int_range is not None:
        lo, hi = attr.int_range
        return range(lo, hi + 1)
    if attr.type.lower() in ("bool", "boolean"):
        return (False, True)
    if attr.string_vocab:
        return attr.string_vocab
    if attr.type in mm.enum_by_name:
        return mm.enum_by_name[attr.type].literals
    raise ValueError(f"No finite domain for {attr.name}")


def _seeds(mm, pre, reads):
    elements = pre.elements if pre else ()
    types = [
        [
            c.id
            for c in mm.classes
            if not c.is_abstract and c.id in mm.get_subtypes(e.class_type)
        ]
        for e in elements
    ]
    if prod(map(len, types)) > MAX_CASES:
        raise ValueError("Too many dynamic type choices")
    remaining = MAX_CASES
    for classes in product(*types):
        source = ConcreteModel()
        choices = {}
        for e, cls in zip(elements, classes):
            source.ensure_node(e.id, mm.class_by_id[cls].name)
            for attr in _attrs(mm, cls):
                domain = _domain(mm, attr)
                if not domain:
                    raise ValueError("Empty attribute domain")
                if attr.name in reads:
                    choices[e.id, attr.name] = domain
                else:
                    source.set_attr(e.id, attr.name, domain[0])
        for link in pre.links if pre else ():
            source.add_edge(str(link.assoc_type), link.source, link.target)
        remaining -= prod(map(len, choices.values()))
        if remaining < 0:
            raise ValueError("Finite valuation budget exceeded")
        for values in product(*choices.values()):
            for (key, attr), value in zip(choices, values):
                source.set_attr(key, attr, value)
            yield source


def _valid(mm, model, *, partial=False):
    """Check both ends of each declared multiplicity and containment forest."""
    nodes = model.nodes
    parents = {}
    counts = Counter()
    for edge in model.edges:
        a = mm.assoc_by_name[edge.assoc_name]
        x, y = edge.source_id, edge.target_id
        for direction, node, cls in ((0, x, a.source_class), (1, y, a.target_class)):
            if mm.class_by_name[nodes[node].class_name].id not in mm.get_subtypes(cls):
                return False
            counts[a.id, direction, node] += 1
        if a.is_containment:
            if y in parents:
                return False
            parents[y] = x
    for key, node in nodes.items():
        cls = mm.class_by_name[node.class_name]
        if cls.is_abstract:
            return False
        for attr in _attrs(mm, cls.id):
            if node.attrs.get(attr.name) not in _domain(mm, attr):
                return False
        seen = set()
        x = key
        while x in parents:
            if x in seen:
                return False
            seen.add(x)
            x = parents[x]
        for a in mm.associations:
            for direction, end, (lo, hi) in (
                (0, a.source_class, a.target_mult),
                (1, a.target_class, a.source_mult),
            ):
                if cls.id not in mm.get_subtypes(end):
                    continue
                count = counts[a.id, direction, key]
                if (not partial and count < lo) or (
                    hi is not None and hi >= 0 and count > hi
                ):
                    return False
    return True


def _missing(mm, model):
    for key, node in model.nodes.items():
        cls = mm.class_by_name[node.class_name].id
        for a in mm.associations:
            for reverse, start, end, lower in (
                (False, a.source_class, a.target_class, a.target_mult[0]),
                (True, a.target_class, a.source_class, a.source_mult[0]),
            ):
                if not lower or cls not in mm.get_subtypes(start):
                    continue
                have = sum(
                    e.assoc_name == a.name
                    and (e.target_id if reverse else e.source_id) == key
                    for e in model.edges
                )
                if have < lower:
                    yield key, a, end, reverse


def _completions(mm, model, gap, reads):
    """Cover every neighbour choice up to renaming. Preserve possible aliases."""
    key, assoc, end, reverse = gap
    if reverse and assoc.is_containment:
        cls = mm.class_by_name[model.nodes[key].class_name].id
        if any(
            a != assoc and a.is_containment and cls in mm.get_subtypes(a.target_class)
            for a in mm.associations
        ):
            raise ValueError("Alternative containment roles need separate analysis")
    types = mm.get_subtypes(end)

    def attach(other, graph):
        x, y = (other, key) if reverse else (key, other)
        return graph.add_edge(assoc.name, x, y)

    for other, node in model.nodes.items():
        if mm.class_by_name[node.class_name].id in types:
            graph = model.snapshot()
            if attach(other, graph):
                yield graph
    if len(model.nodes) >= MAX_PROBE_NODES:
        raise ValueError("Source completion budget exceeded")
    for cls in mm.classes:
        if cls.is_abstract or cls.id not in types:
            continue
        graph = model.snapshot()
        fresh = graph.generate_node_id("required")
        while fresh in graph.nodes:
            fresh = graph.generate_node_id("required")
        graph.ensure_node(fresh, cls.name)
        attach(fresh, graph)
        attrs = list(_attrs(mm, cls.id))
        domains = [_domain(mm, a) for a in attrs]
        domains = [d if a.name in reads else d[:1] for a, d in zip(attrs, domains)]
        if prod(map(len, domains)) > MAX_CASES:
            raise ValueError("Mandatory neighbour valuation budget exceeded")
        for values in product(*domains):
            for attr, value in zip(attrs, values):
                graph.set_attr(fresh, attr.name, value)
            yield graph


def _extension(t, seed, reads):
    """Probe missing types at their match arity and across finite values.

    A heuristic to *find* ambiguous resolutions. Its failure proves nothing.
    """
    mm = t.source_metamodel
    model = seed.snapshot()
    present = {n.class_name for n in model.nodes.values()}
    needed = Counter()
    for r in t.all_rules:
        needed |= Counter(m.class_type for m in r.match_elements)
    for c in mm.classes:
        if c.name in present or c.is_abstract or not needed[c.id]:
            continue
        attrs = list(_attrs(mm, c.id))
        domains = [_domain(mm, a) for a in attrs]
        domains = [d if a.name in reads else d[:1] for a, d in zip(attrs, domains)]
        if prod(map(len, domains)) * needed[c.id] + len(model.nodes) > MAX_PROBE_NODES:
            continue
        for values in product(*domains):
            for _ in range(needed[c.id]):
                key = model.generate_node_id("extra")
                while key in model.nodes:
                    key = model.generate_node_id("extra")
                model.ensure_node(key, c.name)
                for attr, value in zip(attrs, values):
                    model.set_attr(key, attr.name, value)
    return model


def _check(t, source, prop):
    mm = t.source_metamodel
    counts = Counter(n.class_name for n in source.nodes.values())

    def size(cls):
        return sum(counts[mm.class_by_id[k].name] for k in mm.get_subtypes(cls))

    if (
        sum(prod(size(e.class_type) for e in r.match_elements) for r in t.all_rules)
        > MAX_MATCHES
    ):
        raise ValueError("Concrete replay budget exceeded")
    out, _ = execute_transformation(t, source)
    # ShouldFail is a test convention, not a logical connective.
    return check_property_concrete(
        t, source, out, out.traces, replace(prop, name="Contract")
    )


def _witness(source, result):
    ids = defaultdict(list)
    index = {}
    attrs = {}
    for key, n in source.nodes.items():
        slots = ids[n.class_name]
        index[key] = len(slots)
        slots.append(index[key])
        attrs[key] = {
            "class": n.class_name,
            "slot": index[key],
            "attributes": dict(n.attrs),
        }
    links = defaultdict(list)
    for e in source.edges:
        links[e.assoc_name].append((index[e.source_id], index[e.target_id]))
    return Certificate(
        "VIOLATED",
        "Replayed on a well-formed source with the full transformation",
        {
            "source_elements": dict(ids),
            "source_links": dict(links),
            "nodes": attrs,
            "edges": sorted(
                (e.assoc_name, e.source_id, e.target_id) for e in source.edges
            ),
            "violating_pre_match": result.violating_pre_match,
            "reason": result.message,
        },
    )


def certify(t, prop, timeout_ms=30000):
    if prop.extended:
        from .counting import verify_count
        return verify_count(t, prop, timeout_ms)
    return _positive(t, prop)


def _positive(t, prop):
    """Return a proof, a replayed violation, or an explicit refusal to conclude."""
    try:
        valid, violations = check_fragment(t, prop)
        if not valid:
            return Certificate("UNKNOWN", violations[0].reason)
        reads = check_locality(t, prop)
        projection, issues = stable_projection(t)
        mm = t.source_metamodel
        checked = 0

        def visit(graph):
            nonlocal checked
            checked += 1
            if checked > MAX_CASES:
                raise ValueError("Source case budget exceeded")
            if not _valid(mm, graph, partial=True):
                return None
            pre = prop.precondition
            if pre and not _find_bindings(
                mm, graph, pre.elements, pre.links, pre.constraint, first_only=True
            ):
                return None
            result = _check(projection, graph, prop)
            if result.status in ("holds", "precondition_never_matched"):
                return None
            gap = next(_missing(mm, graph), None)
            if gap:
                for extension in _completions(mm, graph, gap, reads):
                    decision = visit(extension)
                    if decision is not None:
                        return decision
                return None
            if not _valid(mm, graph):
                raise ValueError("Unresolved well-formedness obligation")
            full = _check(t, graph, prop) if issues else result
            if full.status == "violated":
                return _witness(graph, full)
            # Projection failed but the original transformation passed.
            # Probe for blocking producers, never conclude from their absence.
            extended = _extension(t, graph, reads)
            if _valid(mm, extended):
                full = _check(t, extended, prop)
                if full.status == "violated":
                    return _witness(extended, full)
            return Certificate("UNKNOWN", issues[0] if issues else "No stable witness")

        for seed in _seeds(mm, prop.precondition, reads):
            decision = visit(seed)
            if decision is not None:
                return decision
        return Certificate(
            "HOLDS", f"Stable projection verified across {checked} source cases"
        )
    except (
        ValueError,
        KeyError,
        TypeError,
        ArithmeticError,
        RuntimeError,
        IndexError,
        NotImplementedError,
    ) as exc:
        return Certificate("UNKNOWN", f"Certificate unavailable: {exc}")
