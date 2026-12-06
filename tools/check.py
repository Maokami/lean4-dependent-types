"""Run the book's examples and check each intended failure in isolation."""
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def lean(path):
    return subprocess.run(["lean", str(path)], cwd=ROOT, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)


for unit, expected in (("Values", ["nextTray 7 : Nat", "9", "fits 7 : Bool", "false"]),
                       ("Slots", ["47", "longer : Vector Nat (3 + 1)", "59"])):
    for folder in ("start", "solutions"):
        result = lean(ROOT / "docs" / folder / (unit + ".lean"))
        result.check_returncode()
        if folder == "solutions" and result.stdout.splitlines() != expected:
            raise SystemExit(result.stdout)
        print("통과", folder, unit, result.stdout.strip())

cases = [
    ("Values", "def tally : Nat := fits 7", ["Type mismatch", "Bool", "Nat"]),
    ("Slots", "def outside : Fin 3 := ⟨3, by decide⟩", ["3 < 3", "is false"]),
    ("Slots", "def stale : Vector Nat 3 := stamps.push 59",
     ["Type mismatch", "Vector Nat (3 + 1)", "Vector Nat 3"]),
]
with tempfile.TemporaryDirectory() as temp:
    for unit, command, diagnostic in cases:
        source = ROOT / "docs" / "start" / (unit + ".lean")
        path = Path(temp) / "Trial.lean"
        path.write_text(source.read_text() + "\n" + command + "\n")
        result = lean(path)
        if result.returncode != 1 or not all(s in result.stdout for s in diagnostic):
            raise SystemExit("예상과 다른 진단\n" + result.stdout)
        print("예상한 거절", command)
