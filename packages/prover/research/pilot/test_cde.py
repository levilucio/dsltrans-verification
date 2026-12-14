import itertools
import unittest
from lark import UnexpectedInput
from cde import compile_sentence, rows

english = {r["id"]: r["domain"] for r in rows("english.tsv")}
controlled = {r["id"]: r["controlled"] for r in rows("controlled.tsv")}


def compile_case(code):
    return compile_sentence(english[code.rstrip("ab")], controlled[code])


class TestCDE(unittest.TestCase):
    def test_inventory(self):
        clauses = [p for code in controlled for p in compile_case(code)]
        self.assertEqual(len(clauses), 29)
        self.assertEqual(len(set(english.values())), 9)
        self.assertEqual(
            set(english) - {k.rstrip("ab") for k in controlled},
            {"U5", "D4", "R4", "B3", "J2", "L3"},
        )

    def test_conditional(self):
        must, local, enrolled = compile_case("U2")
        self.assertEqual(must["root"], "G")
        self.assertEqual(must["traces"], [["R", "C"], ["A", "S"]])
        self.assertIn(["accessLogs", "R", "G"], must["links"])
        self.assertEqual(local["excluded"], [["members", "D", "S"]])
        self.assertEqual(enrolled["excluded"], [["enrolled", "S", "C"]])
        for neg in [local, enrolled]:
            self.assertEqual(neg["required"], [["courses", "D", "C"]])
            self.assertEqual(neg["links"], must["links"])
            self.assertEqual(neg["quantifier"], "absent")
        for d, e, n in itertools.product([True, False], [True, False], range(3)):
            truth = {"members": d, "enrolled": e, "courses": True}

            def holds(g):
                active = all(truth[a] for a, *_ in g["required"]) and all(
                    not truth[a] for a, *_ in g["excluded"]
                )
                return not active or n == g["k"]

            self.assertEqual(
                all(holds(g) for g in (must, local, enrolled)), n == int(d and e)
            )

    def test_alias(self):
        (g,) = compile_case("D3")
        self.assertIn(["dst", "X", "Q"], g["links"])
        self.assertIn(["src", "Y", "Q"], g["links"])
        self.assertEqual(
            compile_case("D2")[0]["required"], [["src", "D", "A"], ["dst", "D", "A"]]
        )

    def test_macros(self):
        (g,) = compile_case("B1")
        self.assertEqual(list(g["target"].values()).count("InputArc"), 2)
        self.assertEqual(list(g["target"].values()).count("OutputArc"), 2)
        self.assertEqual(len(g["links"]), 8)
        (f,) = compile_case("F2")
        self.assertEqual(list(f["target"].values()).count("Arc"), 2)
        self.assertEqual({l[0] for l in f["links"]}, {"dstT", "srcP", "srcT", "dstP"})

    def test_not_shared(self):
        (g,) = compile_case("S4b")
        self.assertEqual(g["traces"], [["P", "A"], ["P", "B"]])
        self.assertEqual(g["quantifier"], "absent")

    def test_bad_statements(self):
        for code, old, new in [
            ("U4", "S is enrolled in C", "C is enrolled in S"),
            ("U4", "in C", "in D"),
            ("U4", "R for C", "R for S"),
            ("U4", "G is issued to", "K is issued to"),
            ("U4", "R for C", "G for C"),
            ("U4", "at least one", "some"),
            ("U4", "at least one", "exactly two"),
            ("U4", "a resource", "another resource"),
            ("U2", "and S is enrolled", "or S is enrolled"),
            ("U2", "S is enrolled", "S is not enrolled"),
            ("A2", "another role", "role"),
            ("B2", "another place", "a place"),
            ("S1", "two places", "two arcs"),
        ]:
            with (
                self.subTest(code=code, old=old, new=new),
                self.assertRaises((ValueError, UnexpectedInput)),
            ):
                compile_sentence(english[code], controlled[code].replace(old, new))


if __name__ == "__main__":
    unittest.main()
