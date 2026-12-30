"""Check the source import closure and consistency of the three theorem lists."""
from pathlib import Path
import re

if not __debug__:
    raise SystemExit("Run without Python optimization so assertions are checked.")


def inventory(file, pattern):
    names = re.findall(pattern, Path(file).read_text())
    assert len(set(names)) == len(names), f"duplicate names in {file}"
    return set(names)


pending, reached = [Path("Flow21123.lean")], set()
while pending:
    src = pending.pop()
    if src in reached:
        continue
    reached.add(src)
    for mod in re.findall(r"^import (Flow21123\.[\w.]+)", src.read_text(), re.M):
        pending.append(Path(mod.replace(".", "/") + ".lean"))
sources = set(Path("Flow21123").rglob("*.lean")) | {Path("Flow21123.lean")}
assert sources == reached, sources ^ reached
root = inventory("Flow21123.lean", r"#print axioms (Flow\.[\w.]+)")
index = set(re.findall(r"#(?:print|check) @?(Flow\.[\w.]+)", Path("Statements.lean").read_text()))
block = Path("Replay.lean").read_text().split("def required :", 1)[1].split("def allowedAxioms", 1)[0]
required = re.findall(r"`(Flow\.[\w.]+)", block)
assert len(set(required)) == len(required)
assert set(required) == root, set(required) ^ root
assert root <= index, root - index
print(f"{len(sources)} project modules reachable, {len(root)} required names in each index.")

# A resolved reference tells the reader which statement to inspect. It cannot
# by itself check the correspondence between an English and a Lean statement.
references = inventory("checks/paper-names.txt", r"Flow\.[\w.]+")
assert references <= index, sorted(references - index)
print(f"All {len(references)} distinct Lean references in the manuscript are indexed.")

# In the repository, also compare the list against the LaTeX source.
# The standalone supplement contains the same list and can be checked separately.
for source in (Path("paper/flows.tex"), Path("../../kourovka-21-123/flows.tex")):
    if source.is_file():
        paper = source.read_text()
        labels = [x.replace("\\_", "_") for x in re.findall(r"\\lean\{([^}]+)\}", paper)]
        other = {"Flow", "Flow21123", "propext", "Classical.choice", "Quot.sound", "sorry",
                 "Short.lean", "Dynkin.lean", "Lyndon.lean", "Statements.lean"}
        cited = {"Flow." + name.split()[0] for name in labels if name not in other}
        assert cited == references, sorted(cited ^ references)
        print(f"Manuscript checked against {source}.")
