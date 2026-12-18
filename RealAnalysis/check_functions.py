from pathlib import Path
import re
import sys

modules = sorted(Path("FunctionsAndGraphs").glob("*.lean"))
if not modules:
    raise ValueError("No chapter modules")
imports, names = [], []
for path in modules:
    imports.append(f"import FunctionsAndGraphs.{path.stem}")
    source = path.read_text(encoding="utf8")
    if re.search(r"\b(sorry|sorryAx|axiom|admit|unsafe|native_decide|implemented_by)\b", source):
        raise ValueError(path)
    local = re.findall(r"^theorem (\w+)", source, re.M)
    if not local or len(local) != len(set(local)):
        raise ValueError(path)
    names.extend("PhysicsDegree.Calculus." + path.stem + "." + n for n in local)
if sys.argv[1] == "generate":
    Path("FunctionsAndGraphs.lean").write_text("\n".join(imports)+"\n", encoding="utf8")
    Path("FunctionsAudit.lean").write_text("import FunctionsAndGraphs\n" +
        "".join("#print axioms "+n+"\n" for n in names), encoding="utf8")
    print(f"Generated {len(names)} targets")
else:
    reports = re.findall(
        r"^'([\w.]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])$",
        Path("functions.log").read_text(encoding="utf8"), re.M)
    if sorted(n for n, _ in reports) != sorted(names):
        raise ValueError("Incomplete Functions and Graphs audit")
    for n, deps in reports:
        if set(map(str.strip, deps.split(","))) - {"", "propext", "Classical.choice", "Quot.sound"}:
            raise ValueError((n, deps))
    print(f"Verified {len(names)} Functions and Graphs theorems")
