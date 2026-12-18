from pathlib import Path
import re
import sys

modules = sorted(Path("IntegralApplications").glob("*.lean"))
if not modules:
    raise ValueError("No chapter modules")
imports, names = [], []
for path in modules:
    imports.append(f"import IntegralApplications.{path.stem}")
    source = path.read_text(encoding="utf8")
    if re.search(r"\b(sorry|sorryAx|axiom|admit|unsafe|native_decide|implemented_by)\b", source):
        raise ValueError(path)
    local = re.findall(r"^theorem ([\w.]+)", source, re.M)
    if not local or len(local) != len(set(local)):
        raise ValueError(path)
    names.extend("PhysicsDegree.IntegralApplications." + path.stem + "." + n for n in local)
from collections import defaultdict
import csv

index = Path("../docs/coverage/IntegralApplications.csv")
with index.open(encoding="utf8") as handle:
    reader = csv.DictReader(handle)
    columns = reader.fieldnames
    records = list(reader)
expected = {(kind, i) for kind, last in
            [("exercise", 460), ("example", 51), ("checkpoint", 51), ("law", 21), ("project", 6)]
            for i in range(1, last + 1)}
if len(records) != len(expected) or {(r["Kind"], int(r["Number"])) for r in records} != expected:
    raise ValueError("Missing or repeated source items")
by_number = defaultdict(list)
for name in names:
    module, short = name.split(".", 3)[2:]
    match = re.match(r"(exercise|checkpoint|example|law|project)([0-9]+)", short)
    if match:
        by_number[(module, *match.groups())].append(short)
for row in records:
    key = (row["Module"], row["Kind"], row["Number"])
    targets = by_number.pop(key, [])
    if not targets or not 1 <= int(row["PDF page"]) <= 140:
        raise ValueError(f"Unmapped item or invalid page {key}")
    if sys.argv[1] == "generate":
        row["Related declarations"] = " ".join(targets)
    elif row["Related declarations"].split() != targets:
        raise ValueError(f"Stale mapping for {key}")
if by_number:
    raise ValueError(f"Unknown source numbers {list(by_number)}")
if sys.argv[1] == "generate":
    with index.open("w", encoding="utf8", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=columns, lineterminator="\n")
        writer.writeheader()
        writer.writerows(records)
print(f"Checked {len(records)} numbered chapter items")

if sys.argv[1] == "generate":
    Path("IntegralApplications.lean").write_text("\n".join(imports)+"\n", encoding="utf8")
    Path("IntegralApplicationsAudit.lean").write_text("import IntegralApplications\n" +
        "".join("#print axioms "+n+"\n" for n in names), encoding="utf8")
    print(f"Generated {len(names)} targets")
else:
    reports = re.findall(
        r"^'([\w.]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])$",
        Path("integral_applications.log").read_text(encoding="utf8"), re.M)
    if sorted(n for n, _ in reports) != sorted(names):
        raise ValueError("Incomplete IntegralApplications audit")
    for n, deps in reports:
        if set(map(str.strip, deps.split(","))) - {"", "propext", "Classical.choice", "Quot.sound"}:
            raise ValueError((n, deps))
    print(f"Verified {len(names)} IntegralApplications theorems")

lines = {}
for path in modules:
    for number, line in enumerate(path.read_text(encoding="utf8").splitlines(), 1):
        m = re.match(r"^theorem ([\w.]+)", line)
        if m:
            lines[path.stem, m[1]] = number
guide = index.with_suffix(".md")
intro = guide.read_text(encoding="utf8").split("<!-- generated links -->")[0]
output = ["<!-- generated links -->"]
previous = None
for row in records:
    kind = row["Kind"]
    if kind != previous:
        output.extend(["", "### " + ("Project steps" if kind == "project" else kind.title() + "s"), "",
                       "| Number | PDF page | Lean declarations |", "| ---: | ---: | --- |"])
        previous = kind
    module = row["Module"]
    links = []
    for short in row["Related declarations"].split():
        line = lines[module, short]
        links.append(f"[{short}](../../RealAnalysis/IntegralApplications/{module}.lean#L{line})")
    output.append("| {} | {} | {} |".format(row["Number"], row["PDF page"], ", ".join(links)))
contents = intro + "\n".join(output) + "\n"
if sys.argv[1] == "generate":
    guide.write_text(contents, encoding="utf8")
elif guide.read_text(encoding="utf8") != contents:
    raise ValueError("Regenerate the chapter proof links with python3 check_integral_applications.py generate")
