from pathlib import Path
import csv
import re

source = Path("RealAnalysis.lean").read_text(encoding="utf8")
if re.search(r"\b(sorry|sorryAx|axiom|admit|unsafe|native_decide)\b", source):
    raise ValueError("Disallowed declaration or proof")
expected = sorted(re.findall(r"^theorem (\w+)", source, re.M))
# Keep the source concordances in sync as declarations are edited.
for stem, first, last, width in [
    ("workQuestion", 1, 22, 2), ("workProblem", 23, 108, 1),
    ("exercise", 21, 39, 1), ("problem", 40, 73, 1)
]:
    for number in range(first, last + 1):
        label = f"{stem}{number:0{width}d}"
        if not any(re.fullmatch(label + r"[A-Za-z]*", name) for name in expected):
            raise ValueError(f"Missing exercise reference {label}")

index = Path("../docs/coverage/UniversityPhysicsExercises.csv")
with index.open(encoding="utf8") as file:
    rows = list(csv.DictReader(file))
keys = set()
mapped = 0
for row in rows:
    key = tuple(int(row[k]) for k in ("Volume", "Chapter", "Item"))
    names = row["Related analysis declarations"].split()
    if key in keys or int(row["PDF page"]) < 1 or not set(names).issubset(expected):
        raise ValueError(f"Invalid exercise entry {row}")
    if key[:2] in {(1, 7), (1, 15)} and not names:
        raise ValueError(f"Missing exercise mapping {key}")
    keys.add(key)
    mapped += bool(names)
if len(keys) != 4647 or len({key[:2] for key in keys}) != 44:
    raise ValueError("Unexpected University Physics inventory size")
print(f"Checked {len(keys)} exercise references, {mapped} mapped to Lean")

reports = re.findall(
    r"^'PhysicsDegree\.RealAnalysis\.(\w+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])$",
    Path("audit.log").read_text(encoding="utf8"), re.M)
if not expected or sorted(n for n, _ in reports) != expected:
    raise ValueError("The audit does not match the declarations")
for name, deps in reports:
    for ax in filter(None, map(str.strip, deps.split(","))):
        if ax not in {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError((name, ax))
print(f"Verified {len(expected)} real analysis theorems")
