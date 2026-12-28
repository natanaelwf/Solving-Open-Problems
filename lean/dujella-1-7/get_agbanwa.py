"""Restore Jamal Agbanwa's first proof and the associated verification files."""

import argparse
import hashlib
from pathlib import Path
from urllib.parse import quote
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parent
REV = "79719911113ab26e43ba06aa70db5c001bdc607c"
REPO = "JAgbanwa/DujellaProject"
# The two trailing spaces in these directory names belong to the upstream paths.
SOURCE = "Problem 1.7(d) /Lean formalization /"
FILES = {
    "FirstProof.lean": "c84a620b4ecf59dfe36f708d26cf125aea11765aff61902114534a9c0e6460e8",
    "CheckFirst.lean": "c5b88c2a4bec352ba683b604fbc8efee40f7e4daf5461f9a14f52d4a32326497",
    "ProofAudit.lean": "26d40e5e2b8e4ef4d00810fa80378b70f00d3b4677978e6094cf1b3b670cd1b0",
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", nargs="?", type=Path, help="Local source directory")
    args = parser.parse_args()
    pending = {}
    for name, digest in FILES.items():
        target = ROOT / name
        if target.exists():
            raw = target.read_bytes()
        elif args.directory:
            raw = (args.directory / name).read_bytes()
        else:
            url = f"https://raw.githubusercontent.com/{REPO}/{REV}/{quote(SOURCE + name)}"
            with urlopen(url, timeout=120) as source:
                raw = source.read()
        if hashlib.sha256(raw).hexdigest() != digest:
            raise ValueError(f"SHA-256 mismatch in {name}")
        if not target.exists():
            pending[target] = raw
        print("OK", digest, name)
    for target, raw in pending.items():
        with target.open("xb") as out:
            out.write(raw)


if __name__ == "__main__":
    main()
