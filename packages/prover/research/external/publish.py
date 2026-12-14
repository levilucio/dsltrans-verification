"""Build the offline review tool and the complete report from the same inventory."""

import csv
import json
from pathlib import Path
from study import load, cde

root = Path(__file__).resolve().parent
items = load()
sources = json.loads((root / "sources.json").read_text())
patterns = json.loads((root / "results/patterns.json").read_text())
with (root / "results/verifier.csv").open() as f:
    verdicts = {r["property"]: r["verdict"] for r in csv.DictReader(f)}
md = (root / "findings.md").read_text()
for code, (title, author, url, intro) in sources.items():
    md += f"\n### {code} · [{title}]({url})\n\n{author}. {intro}\n"
    for k, item in items.items():
        if k[0] != code:
            continue
        item["blocks"] = [
            dict(
                text=cde.render(n, g["pattern"]), status=verdicts.get(n, "Schema only")
            )
            for n, g in patterns.items()
            if g["key"] == k
        ]
        md += f"\n**{k} · {item['grade']}** — {item['locator']}\n\n{item['english']}\n"
        for s in item["controlled"]:
            md += "\n> " + s + "\n"
        md += "\n" + item["comment"] + "\n"
(root / "CDSE-External-Study.md").write_text(md)
data = json.dumps([items, sources], ensure_ascii=False).replace("</", "<\\/")
(root / "CDSE-Review.html").write_text(
    (root / "review.template").read_text().replace("DATA_HERE", data)
)
