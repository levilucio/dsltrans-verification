"""Compile one CDSE sentence or verify a transformation's research catalogue."""

import argparse
import json

from patterns.compiler import cde, compile_plan, requirements, verify


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("domain", choices=sorted(cde.LEX))
    parser.add_argument(
        "--sentence", help="Use one controlled requirement instead of the catalogue"
    )
    parser.add_argument(
        "--emit",
        action="store_true",
        help="Only print the generated DSLTrans property blocks",
    )
    args = parser.parse_args()
    rows = [r for r in requirements() if r["domain"] == args.domain]
    if args.sentence:
        rows = [dict(id="Query", domain=args.domain, sentence=args.sentence)]
    if not rows:
        parser.error("Supply --sentence for domains outside the study")
    plan = compile_plan(args.domain, rows)
    if args.emit:
        print(plan.blocks)
        return
    results, checks = verify(plan)
    print(
        json.dumps(
            dict(
                requirements=dict(results),
                groups=plan.groups,
                contracts={
                    name: dict(
                        verdict=r.result.name,
                        complete=r.is_complete,
                        reason=r.message,
                        witness=r.counterexample,
                    )
                    for _, name, r in checks
                },
            ),
            indent=2,
        )
    )
    if any(v != "HOLDS" for _, v in results):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
