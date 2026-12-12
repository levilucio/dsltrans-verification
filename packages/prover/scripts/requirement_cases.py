"""Hand-authored obligations and minimal witnesses for two existing transformations."""

from dataclasses import dataclass, field
from pathlib import Path

from dsltrans.concrete_model import ConcreteModel

EXAMPLES = Path(__file__).resolve().parents[1] / "examples"
DEPLOY = "component2deployment"
CAMPUS = "university2itsystem"


@dataclass
class Contract:
    name: str
    requirement: str
    domain: str
    source: dict = field(default_factory=dict)
    target: dict = field(default_factory=dict)
    inputs: list = field(default_factory=list)
    outputs: list = field(default_factory=list)
    traces: list = field(default_factory=list)

    def pair(self, src, src_type, tgt, tgt_type):
        self.source[src] = src_type
        self.target[tgt] = tgt_type
        self.traces.append((tgt, src))

    def witness(self):
        model = ConcreteModel()
        for key, cls in self.source.items():
            model.ensure_node(key, cls)
        for link in self.inputs:
            model.add_edge(*link)
        return model

    def render(self):
        pre = [f"any {n} : {c}" for n, c in self.source.items()]
        pre += [
            f"direct i{i} : {a} -- {x}.{y}" for i, (a, x, y) in enumerate(self.inputs)
        ]
        post = [f"{n} : {c}" for n, c in self.target.items()]
        post += [f"o{i} : {a} -- {x}.{y}" for i, (a, x, y) in enumerate(self.outputs)]
        post += [f"{t} <--trace-- {s}" for t, s in self.traces]
        lines = [
            f"// {self.requirement}",
            f"property {self.name} {{",
            "    precondition {",
        ]
        lines += ["        " + line for line in pre] + ["    }", "    postcondition {"]
        lines += ["        " + line for line in post] + ["    }", "}"]
        return "\n".join(lines)


def topology(name, text, edges):
    """Two-letter pairs denote directed dependencies in a single model."""
    c = Contract(name, text, DEPLOY)
    c.pair("model", "ComponentModel", "deploy", "DeploymentModel")
    for node in sorted(set("".join(edges))):
        c.pair(node, "ComponentNode", "n" + node, "Node")
        c.inputs.append(("nodes", "model", node))
        c.outputs.append(("nodes", "deploy", "n" + node))
    for i, (a, b) in enumerate(edges):
        e, link = f"dep{i}", f"wire{i}"
        c.pair(e, "Dependency", link, "Connector")
        c.inputs.extend([("edges", "model", e), ("src", e, a), ("dst", e, b)])
        c.outputs.extend(
            [("edges", "deploy", link), ("src", link, "n" + a), ("dst", link, "n" + b)]
        )
        # Each connector must also have provenance to the named endpoints.
        c.traces.extend((link, n) for n in dict.fromkeys((a, b)))
    return c


def campus(name, text, entries, *, owner=True, staff=True, separate=False):
    """Each entry is a course, its professor and its enrolled students."""
    c = Contract(name, text, CAMPUS)
    c.pair("uni", "University", "sys", "System")
    for dept in ["d", "other"] if separate else ["d"]:
        c.pair(dept, "Department", "g" + dept, "UserGroup")
        c.inputs.append(("depts", "uni", dept))
        c.outputs.append(("groups", "sys", "g" + dept))

    def member(person, teaching):
        if person in c.source:
            return
        dept = "d" if teaching or not separate else "other"
        c.pair(
            person,
            "Professor" if teaching else "Student",
            "acc" + person,
            "StaffAccount" if teaching else "StudentAccount",
        )
        c.inputs.append(("members", dept, person))
        c.outputs.append(("accounts", "g" + dept, "acc" + person))

    def grant(person, course):
        record = "grant" + person + course
        c.target[record] = "AccessRecord"
        c.outputs.extend(
            [
                ("accessLogs", "r" + course, record),
                ("grantedTo", record, "acc" + person),
            ]
        )
        c.traces.extend([(record, person), (record, course)])

    for course, prof, students in entries:
        member(prof, True)
        c.pair(course, "Course", "r" + course, "Resource")
        c.inputs.extend([("courses", "d", course), ("teaches", prof, course)])
        c.outputs.append(("resources", "gd", "r" + course))
        if owner:
            c.outputs.append(("owner", "r" + course, "acc" + prof))
        if staff:
            grant(prof, course)
        for student in students:
            member(student, False)
            c.inputs.append(("enrolled", student, course))
            grant(student, course)
    return c


def cases():
    yield topology(
        "D00Hop",
        "Each dependency between distinct components shall yield a directed connector linking their deployed nodes in the same deployment.",
        ["ab"],
    )
    yield topology(
        "D01Relay",
        "A request forwarded through a relay shall keep both directed hops through the same deployed relay.",
        ["ab", "bc"],
    )
    yield topology(
        "D02Duplex",
        "A request and its return channel shall remain two opposite connectors between the same two nodes.",
        ["ab", "ba"],
    )
    yield topology(
        "D03Parallel",
        "Two distinct dependencies from the same sender to the same receiver shall remain separately traceable connectors.",
        ["ab", "ab"],
    )
    yield topology(
        "D04FanOut",
        "When one publisher feeds three subscribers, the deployment shall retain all three deliveries from one publisher.",
        ["ab", "ac", "ad"],
    )
    yield topology(
        "D05FanIn",
        "When three producers feed one collector, all three connectors shall terminate at that collector.",
        ["ad", "bd", "cd"],
    )
    yield topology(
        "D06Feedback",
        "A three-stage feedback loop shall close on the original node after all three directed hops.",
        ["ab", "bc", "ca"],
    )
    yield topology(
        "D07Diamond",
        "Two branches through distinct processors shall rejoin at the same sink, preserving both two-hop paths.",
        ["ab", "ac", "bd", "cd"],
    )
    yield topology(
        "D08Bypass",
        "A two-stage processing chain and its direct bypass shall share the original endpoints.",
        ["ab", "bc", "ac"],
    )
    yield topology(
        "D09Failover",
        "Both paths through a redundant pair and the directed primary-to-standby handoff shall survive together.",
        ["ab", "ac", "bd", "cd", "bc"],
    )
    yield topology(
        "D10Loopback",
        "A component that depends on itself shall receive a connector from its deployed node back to that node.",
        ["aa"],
    )
    yield topology(
        "D11Cascade",
        "A request crossing five successive interfaces shall retain the order of its six components and all five handoffs.",
        ["ab", "bc", "cd", "de", "ef"],
    )
    yield topology(
        "D12TwoStage",
        "Two independent branches shall rejoin at a common relay and split again before reaching the same final sink. Both joins shall preserve identity.",
        ["ab", "ac", "bd", "cd", "de", "df", "eg", "fg"],
    )
    yield campus(
        "U01Ownership",
        "The professor teaching a course shall own its resource in the same department group.",
        [("c", "p", "")],
        staff=False,
    )
    yield campus(
        "U02Instructor",
        "The instructor shall have a staff grant on the resource they own.",
        [("c", "p", "")],
    )
    yield campus(
        "U03Enrollment",
        "An enrolled student shall have a grant on the course resource in the student's department.",
        [("c", "p", "s")],
        owner=False,
        staff=False,
    )
    yield campus(
        "U04SharedCourse",
        "Instructor and enrolled student shall have distinct grants to the same course resource owned by the instructor.",
        [("c", "p", "s")],
    )
    yield campus(
        "U05Cohort",
        "Two students enrolled together shall each receive their own grant alongside the instructor's grant.",
        [("c", "p", "st")],
    )
    yield campus(
        "U06SharedInstructor",
        "One professor teaching two courses shall use the same staff account to own and access both resources.",
        [("c", "p", ""), ("k", "p", "")],
    )
    yield campus(
        "U07SharedStudent",
        "A student taking two courses from different professors shall use one account for both grants, each tied to the correct owner and course.",
        [("c", "p", "s"), ("k", "q", "s")],
    )
    yield campus(
        "U08Roster",
        "Two students sharing two courses shall each have a separate grant for each course, alongside both instructors' ownership and access.",
        [("c", "p", "st"), ("k", "q", "st")],
    )
    yield campus(
        "U09Visiting",
        "A visiting student enrolled across departments shall receive access to the host resource through their home account.",
        [("c", "p", "s")],
        separate=True,
    )
    yield campus(
        "U10Separate",
        "Two distinct students assigned to different courses shall each be granted their own course, with the right instructor, resource and account.",
        [("c", "p", "s"), ("k", "q", "t")],
    )
    yield campus(
        "U11Team",
        "When an instructor teaches two courses with a shared student and a different second student in each, the four student grants and two instructor grants shall use the correct shared accounts.",
        [("c", "p", "st"), ("k", "p", "sv")],
    )


def specification(domain):
    original = (EXAMPLES / f"{domain}_concrete.dslt").read_text()
    prefix = (
        original.split("// Expected to HOLD")[0]
        if domain == DEPLOY
        else original.split("// Properties (Black-Box Testing)")[0]
    )
    return (
        "\n".join(line.rstrip() for line in prefix.strip().splitlines())
        + "\n\n"
        + "\n\n".join(c.render() for c in cases() if c.domain == domain)
        + "\n"
    )
