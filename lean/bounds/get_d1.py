"""Restore the 55 simultaneous approximation modules from the pinned release or a local checkout."""
import hashlib
import sys
import tarfile
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent
REV = "78984fd7d4bb3f4735896e7bfdeb548e3bba9fc9"
PROJECT = "tomislav-math/d1-bound5-lean"
SOURCE = f"https://github.com/{PROJECT}/blob/{REV}/D1Bound5"
URL = f"https://codeload.github.com/{PROJECT}/tar.gz/{REV}"


def read_sources(names):
    if len(sys.argv) == 2:
        path = Path(sys.argv[1]) / "D1Bound5"
        return {name: (path / name).read_bytes() for name in names}
    if len(sys.argv) != 1:
        raise SystemExit("Usage: python3 get_d1.py [path to d1-bound5-lean]")
    # Read only regular source files. Stop as soon as all required modules are present.
    files = {}
    with urllib.request.urlopen(URL, timeout=120) as response:
        with tarfile.open(fileobj=response, mode="r|gz") as archive:
            for member in archive:
                path = Path(member.name)
                if (member.isfile() and len(path.parts) == 3 and path.parts[1] == "D1Bound5"
                        and path.name in names):
                    files[path.name] = archive.extractfile(member).read()
                    if len(files) == len(names):
                        break
    if missing := names.difference(files):
        raise SystemExit(f"Missing archive entries: {sorted(missing)}")
    return files


def adapt(name, raw):
    lines = raw.decode("utf-8").splitlines(keepends=True)
    label = "Source file"
    if name == "BennettIntegralRowSelection.lean":
        label = "Adapted for Lean 4.34.1"
        del lines[62:98]
        del lines[4]
        lines[1] = "import Mathlib.Analysis.Complex.Basic\n"
    if name == "BennettRootTransfer.lean":
        label = "Adapted for Lean 4.34.1"
        del lines[124:189]
        del lines[5]
    # Match the exact bytes of the audited copy. One trailing blank line
    # is absent from the reference copy of HalfBinomialConvolutionAbs.lean.
    if name == "HalfBinomialConvolutionAbs.lean" and lines[-1] == "\n":
        lines.pop()
    head = (f"/- {label}. Based on the work of Z. Franušić and T. Pejković.\n"
            f"   {SOURCE}/{name} -/\n")
    return (head + "".join(lines)).encode("utf-8")


def main():
    sums = {}
    for line in (ROOT / "D1-SHA256.txt").read_text().splitlines():
        value, filename = line.split()
        if Path(filename).name != filename or not filename.endswith(".lean"):
            raise ValueError(filename)
        sums[filename] = value
    directory = ROOT / "D1Bound5"
    missing = []
    for name, expected in sums.items():
        target = directory / name
        if target.exists():
            if hashlib.sha256(target.read_bytes()).hexdigest() != expected:
                raise SystemExit(f"Preserving a modified local file: {target}")
        else:
            missing.append(name)
    if missing:
        upstream = read_sources(set(missing))
        results = {name: adapt(name, upstream[name]) for name in missing}
        for name, content in results.items():
            if hashlib.sha256(content).hexdigest() != sums[name]:
                raise SystemExit(f"Unexpected content in {name}")
        directory.mkdir(exist_ok=True)
        for name, content in results.items():
            with (directory / name).open("xb") as out:
                out.write(content)
    print(f"D1Bound5 verified. Restored {len(missing)} of {len(sums)} files.")


if __name__ == "__main__":
    main()
