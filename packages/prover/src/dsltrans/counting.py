"""Structural counting contracts. See lean/DSLTrans/Counting.lean.

Lower bounds use positive certificates. Upper bounds search for k+1 distinct
roots, each with its own auxiliary variables. The SMT query is deliberately
a necessary condition: every real witness supplies these production events.
UNSAT rules out violations. A SAT model is only a hint for concrete replay.
"""

from dataclasses import replace
from itertools import islice
from time import perf_counter

import z3

from . import absence
from . import certificates as cert
from .concrete_model import ConcreteModel
from .cutoff import check_fragment
from .model import Cardinality, LinkKind
from .stability import check_locality, determined

MAX_COPIES = 64
MAX_EVENTS = 12000


def validate_contract(t, prop):
    """Reject malformed variables rather than proving an empty domain."""

    def pattern(mm, elements, links):
        declarations = {e.id: e.class_type for e in elements}
        if len(declarations) != len(elements):
            raise ValueError("Duplicate pattern variable")
        for cls in declarations.values():
            if cls not in mm.class_by_id:
                raise ValueError(f"Unknown class {cls}")
        for link in links:
            assoc = mm.assoc_by_name[str(link.assoc_type)]
            for var, cls in (
                (link.source, assoc.source_class),
                (link.target, assoc.target_class),
            ):
                if not mm.get_subtypes(declarations[var]) & mm.get_subtypes(cls):
                    raise ValueError(f"Incompatible endpoint {var} of {assoc.name}")
        return declarations

    p, q = prop.precondition, prop.postcondition
    src = pattern(
        t.source_metamodel,
        p.elements if p else (),
        (p.links if p else ()) + prop.without,
    )
    dst = pattern(t.target_metamodel, q.elements, q.links)
    if any(link.kind != LinkKind.DIRECT for link in prop.without):
        raise ValueError("Only direct links can be excluded")
    if any(x not in dst or y not in src for x, y in q.trace_links):
        raise ValueError("Unbound trace variable")
    if (
        prop.cardinality
        and prop.cardinality.root is not None
        and prop.cardinality.root not in dst
    ):
        raise ValueError("Unbound count root")
    for rule in t.all_rules:
        pattern(t.source_metamodel, rule.match_elements, rule.match_links)
        pattern(t.target_metamodel, rule.apply_elements, rule.apply_links)


class ProductionQuery:
    """Existential inverse image of the observed nodes, links and traces.

    Source and target IDs have separate roles. Uninterpreted functions model
    the class of an ID and the target creation key (site, source tuple).
    Every actual run admits such an interpretation. Guards, other required
    reads and most well-formedness tests can safely be omitted *only* for
    refutation by UNSAT. They are checked on the actual counterexample.
    """

    def __init__(self, t, prop):
        self.t, self.prop = t, prop
        self.mm = t.source_metamodel
        self.solver = z3.Solver()
        self.classes = [c for c in self.mm.classes if not c.is_abstract]
        self.src_type = z3.Function("classOf", z3.IntSort(), z3.IntSort())
        self.tag = z3.Function("siteOf", z3.IntSort(), z3.IntSort())
        self.args = [
            z3.Function(f"arg{i}", z3.IntSort(), z3.IntSort())
            for i in range(max((len(r.match_elements) for r in t.all_rules), default=0))
        ]
        self.sites = {}
        self.edges = {}
        for layer, block in enumerate(t.layers):
            for r in block.rules:
                for e in r.apply_elements:
                    if e.id not in r.backward_link_apply_elements:
                        self.sites[r.name, e.id] = (len(self.sites), layer, r, e)
                for link in r.apply_links:
                    self.edges.setdefault(str(link.assoc_type), []).append(
                        (layer, r, link)
                    )
        self.events = []
        p = prop.precondition
        self.pre = self.fresh(p.elements if p else ())
        self.solver.add(
            self.match(p.elements if p else (), p.links if p else (), self.pre)
        )
        for link in prop.without:
            # Negate only relation membership, never a partial function.
            self.solver.add(z3.Not(self.relation(link, self.pre)))

    @staticmethod
    def fresh(elements):
        return {e.id: z3.FreshInt("v") for e in elements}

    @staticmethod
    def relation(link, env):
        rel = z3.Function(
            f"edge_{link.assoc_type}", z3.IntSort(), z3.IntSort(), z3.BoolSort()
        )
        return rel(env[link.source], env[link.target])

    def match(self, elements, links, env):
        parts = [z3.Distinct(*env.values())] if len(env) > 1 else []
        for e in elements:
            types = self.mm.get_subtypes(e.class_type)
            parts.append(
                z3.Or(
                    [
                        self.src_type(env[e.id]) == i
                        for i, c in enumerate(self.classes)
                        if c.id in types
                    ]
                )
            )
        for link in links:
            a = self.mm.assoc_by_name[str(link.assoc_type)]
            x, y = env[link.source], env[link.target]
            parts.append(self.relation(link, env))
            for side, mult, key, value in (
                ("dst", a.target_mult, x, y),
                ("src", a.source_mult, y, x),
            ):
                if mult[1] == 1:
                    fun = z3.Function(f"{side}_{a.name}", z3.IntSort(), z3.IntSort())
                    parts.append(fun(key) == value)
        return z3.And(parts)

    def creation(self, obj, r, var, env):
        site = self.sites[r.name, var][0]
        # An application of a given fresh site to a tuple is deterministic.
        make = z3.Function(f"make{site}", *([z3.IntSort()] * (len(env) + 1)))
        return z3.And(
            self.tag(obj) == site,
            obj == make(*env.values()),
            *[arg(obj) == x for arg, x in zip(self.args, env.values())],
        )

    def endpoint(self, obj, layer, rule, var, env):
        if var not in rule.backward_link_apply_elements:
            return self.creation(obj, rule, var, env)
        keys = [
            env[b.match_element] for b in rule.backward_links if b.apply_element == var
        ]
        types = self.t.target_metamodel.get_subtypes(
            rule.apply_element_by_id[var].class_type
        )
        choices = []
        for tag, earlier, producer, created in self.sites.values():
            if earlier >= layer or created.class_type not in types:
                continue
            origins = [a(obj) for a in self.args[: len(producer.match_elements)]]
            choices.append(
                z3.And(
                    self.tag(obj) == tag,
                    *[z3.Or([key == o for o in origins]) for key in keys],
                )
            )
        return z3.Or(choices)

    def event(self, rule, env, *constraints):
        if len(self.events) >= MAX_EVENTS:
            raise ValueError("Production query event limit reached")
        enabled = z3.And(
            self.match(rule.match_elements, rule.match_links, env), *constraints
        )
        self.events.append((enabled, env, rule.match_links))
        return enabled

    def occurrence(self, root_only):
        q = self.prop.postcondition
        root = self.prop.cardinality.root
        elements = [e for e in q.elements if not root_only or e.id == root]
        out = self.fresh(elements)
        if len(out) > 1:
            self.solver.add(z3.Distinct(*out.values()))
        for e in elements:
            obj = out[e.id]
            types = self.t.target_metamodel.get_subtypes(e.class_type)
            required = [self.pre[y] for x, y in q.trace_links if x == e.id]
            choices = []
            for _, _, r, f in self.sites.values():
                if f.class_type not in types:
                    continue
                env = {m.id: a(obj) for m, a in zip(r.match_elements, self.args)}
                choices.append(
                    self.event(
                        r,
                        env,
                        self.creation(obj, r, f.id, env),
                        *[
                            z3.Or([key == origin for origin in env.values()])
                            for key in required
                        ],
                    )
                )
            self.solver.add(z3.Or(choices))
        if not root_only:
            for link in q.links:
                choices = []
                for layer, r, emitted in self.edges.get(str(link.assoc_type), []):
                    env = self.fresh(r.match_elements)
                    choices.append(
                        self.event(
                            r,
                            env,
                            self.endpoint(
                                out[link.source], layer, r, emitted.source, env
                            ),
                            self.endpoint(
                                out[link.target], layer, r, emitted.target, env
                            ),
                        )
                    )
                self.solver.add(z3.Or(choices))
        return out.get(root)

    def source(self):
        model = self.solver.model()
        source = ConcreteModel()

        def add(env, links):
            ids = {}
            for var, term in env.items():
                key = "s" + str(model.eval(term, model_completion=True).as_long())
                ids[var] = key
                cls = self.classes[
                    model.eval(self.src_type(term), model_completion=True).as_long()
                ]
                source.ensure_node(key, cls.name)
                for a in cert._attrs(self.mm, cls.id):
                    source.set_attr(key, a.name, cert._domain(self.mm, a)[0])
            for link in links:
                source.add_edge(
                    str(link.assoc_type), ids[link.source], ids[link.target]
                )

        p = self.prop.precondition
        add(self.pre, p.links if p else ())
        for enabled, env, links in self.events:
            if z3.is_true(model.eval(enabled, model_completion=True)):
                add(env, links)
        return source


def replay(t, prop, seed, reads, deadline):
    """Complete missing lower neighbours, respecting aliases. Failure is inconclusive."""
    remaining = cert.MAX_CASES
    mm = t.source_metamodel

    def visit(graph):
        nonlocal remaining
        remaining -= 1
        if remaining < 0 or perf_counter() >= deadline:
            raise ValueError("Replay budget exhausted")
        if not cert._valid(mm, graph, partial=True):
            return None
        gap = next(cert._missing(mm, graph), None)
        if gap:
            for ext in cert._completions(mm, graph, gap, reads):
                result = visit(ext)
                if result:
                    return result
        elif cert._valid(mm, graph):
            checked = cert._check(t, graph, prop)
            if checked.status == "violated":
                return cert._witness(graph, checked)
        return None

    return visit(seed)


def site_bound(t, prop):
    """A fixed tuple at each fresh site yields at most one qualifying root.

    Count all layers and all subtype-compatible producers, including unmatched
    guards. A trace must originate in some compatible source variable. Only
    singleton origins seed the functional dependency closure.
    """
    root = prop.cardinality.root
    q = prop.postcondition
    classes = t.target_metamodel.get_subtypes(
        next(e.class_type for e in q.elements if e.id == root)
    )
    mm = t.source_metamodel
    src = (
        {e.id: e.class_type for e in prop.precondition.elements}
        if prop.precondition
        else {}
    )
    keys = [mm.get_subtypes(src[y]) for x, y in q.trace_links if x == root]
    total = 0
    for r in t.all_rules:
        sites = sum(
            e.class_type in classes and e.id not in r.backward_link_apply_elements
            for e in r.apply_elements
        )
        if not sites:
            continue
        options = [
            [m.id for m in r.match_elements if mm.get_subtypes(m.class_type) & k]
            for k in keys
        ]
        if not all(options):
            continue
        if not determined(mm, r, options):
            return None
        total += sites
    return total


def single_child(t, prop):
    """One edge site, both ends fresh, with a unary input fixed by the owner.

    Unlike a bound on the child's class, this includes *all* child types.
    It cannot use a declared target multiplicity as a transformation guarantee.
    """
    q = prop.postcondition
    for link in q.links:
        if link.target != prop.cardinality.root or not any(
            owner == link.source for owner, _ in q.trace_links
        ):
            continue
        emitters = [
            (r, edge)
            for r in t.all_rules
            for edge in r.apply_links
            if edge.assoc_type == link.assoc_type
        ]
        if len(emitters) == 1:
            r, edge = emitters[0]
            reused = r.backward_link_apply_elements
            if (
                len(r.match_elements) == 1
                and edge.source not in reused
                and edge.target not in reused
            ):
                return True
    return False


def upper(t, prop, reads, deadline):
    count = prop.cardinality
    if count.root is not None:
        cap = site_bound(t, prop)
        if cap is not None and cap <= count.threshold:
            return cert.Certificate(
                "HOLDS", f"Trace keys bound distinct roots to {cap} creation sites"
            )
        if count.threshold >= 1 and single_child(t, prop):
            return cert.Certificate("HOLDS", "Single fresh child at a unary edge site")
        pre = prop.precondition
        guarded = pre and any(e.where_clause is not None for e in pre.elements)
        if pre and (cap is not None or guarded):
            # A complete pre-match can already expose duplicates. With an
            # explicit input guard, try several valuations since the relaxed
            # production query need not choose one that satisfies the guard.
            # Only a replayed violation can terminate this probe.
            seeds = cert._seeds(t.source_metamodel, pre, reads)
            for seed in islice(seeds, 8 if guarded else 1):
                if perf_counter() >= deadline:
                    break
                if cert._valid(t.source_metamodel, seed):
                    checked = cert._check(t, seed, prop)
                    if checked.status == "violated":
                        return cert._witness(seed, checked)
    q = prop.postcondition
    if count.threshold == 0 or (q.links and q.trace_links):
        reason, extra = absence.analyze(t, prop)
        if reason:
            return cert.Certificate("HOLDS", f"Static absence proof. {reason}")
        if count.root is not None and any(x == count.root for x, _ in extra):
            enriched = replace(q, trace_links=q.trace_links + extra)
            cap = site_bound(t, replace(prop, postcondition=enriched))
            if cap is not None and cap <= count.threshold:
                return cert.Certificate(
                    "HOLDS",
                    f"Inferred traces bound distinct roots to {cap} creation sites",
                )
    copies = count.threshold + 1
    if copies > MAX_COPIES:
        return cert.Certificate("UNKNOWN", "Too many witness copies")
    # If even the root plus its traces cannot occur k+1 times, no joint
    # pattern can. Otherwise retain all auxiliaries, edges and traces.
    use_root = count.root is not None and (
        len(prop.postcondition.elements) > 1 or prop.postcondition.links
    )
    for root_only in [True, False] if use_root else [False]:
        query = ProductionQuery(t, prop)
        roots = [query.occurrence(root_only) for _ in range(copies)]
        if copies > 1:
            query.solver.add(z3.Distinct(*roots))
        if deadline != float("inf"):
            remaining = deadline - perf_counter()
            if remaining <= 0:
                return cert.Certificate("UNKNOWN", "Counting query timeout")
            query.solver.set(timeout=max(1, int(remaining * 1000)))
        answer = query.solver.check()
        if answer == z3.unsat:
            scope = "root and traces" if root_only else "full pattern"
            return cert.Certificate(
                "HOLDS", f"No {copies}-witness violation ({scope}, UNSAT)"
            )
        if answer == z3.unknown:
            return cert.Certificate("UNKNOWN", query.solver.reason_unknown())
        if not root_only:
            result = replay(t, prop, query.source(), reads, deadline)
            if result:
                return result
    return cert.Certificate("UNKNOWN", "Possible production events did not replay")


def verify_count(t, prop, timeout_ms):
    deadline = (
        perf_counter() + timeout_ms / 1000
        if timeout_ms and timeout_ms > 0
        else float("inf")
    )
    try:
        valid, violations = check_fragment(t, prop)
        if not valid:
            return cert.Certificate("UNKNOWN", violations[0].reason)
        reads = check_locality(t, prop)
        c = prop.cardinality
        if not c or c.mode == "atleast":
            return cert._positive(t, prop)
        lower = None
        if c.mode == "exactly" and c.threshold:
            minimum = replace(
                prop, cardinality=Cardinality("atleast", c.threshold, c.root)
            )
            lower = cert._positive(t, minimum)
            if lower.result == "VIOLATED":
                return lower
        result = upper(t, prop, reads, deadline)
        if lower and result.result == "HOLDS":
            return replace(lower, message=f"{lower.message}. {result.message}")
        return result
    except (
        ValueError,
        KeyError,
        TypeError,
        ArithmeticError,
        RuntimeError,
        IndexError,
        NotImplementedError,
        z3.Z3Exception,
    ) as exc:
        return cert.Certificate("UNKNOWN", f"Counting unavailable: {exc}")
