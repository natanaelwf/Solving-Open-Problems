"""Check the paper index and run the independent finite examples."""
import subprocess
import sys
from pathlib import Path

if not __debug__:
    raise SystemExit("Python assertions must be enabled.")
for name in ("coverage", "obstruction", "correspondence", "rank_two", "extensions"):
    subprocess.run([sys.executable, "-B", "checks/" + name + ".py"],
                   cwd=Path(__file__).resolve().parent, check=True)
