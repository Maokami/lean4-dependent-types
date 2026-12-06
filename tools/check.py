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

# The unedited worksheets intentionally have open goals or missing declarations.
from grade import CONTRACTS, grade

for unit in CONTRACTS:
    solution = ROOT / "docs/solutions" / (unit + ".lean")
    if grade(unit, solution):
        raise SystemExit(f"풀이 실패: {unit}")
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "Trial.lean"
        path.write_text((ROOT / "docs/start" / solution.name).read_text() + CONTRACTS[unit])
        if lean(path).returncode == 0:
            raise SystemExit(f"빈 시작 파일이 채점을 통과했습니다: {unit}")
    print("완성본 통과 / 시작 파일 미완성 확인", unit)

negative = [
    ("FirstProof", "example {A B C : Prop} (ship : B → C) (scan : A) : C := ship scan", "Application type mismatch"),
    ("Cases", "example {A B : Prop} (h : A ∨ B) : True := by\n  cases h with\n  | inl _ => trivial", "inr"),
    ("Equal", "example (a b : Nat) (_h : a = b) : afterLabel a = afterLabel b := by rfl", "rfl"),
    ("Induction", "example (xs ys : List Nat) : labels (xs ++ ys) = labels xs + labels ys := by rfl", "rfl"),
    ("Slots", "def impossible : Fin 0 := ⟨0, by decide⟩", "0 < 0"),
    ("Bound", "example : checkedSlot 0 0 ≠ none := by decide", "is false"),
]
with tempfile.TemporaryDirectory() as folder:
    for unit, experiment, diagnostic in negative:
        path = Path(folder) / "Counter.lean"
        path.write_text((ROOT / "docs/solutions" / (unit + ".lean")).read_text() + "\n" + experiment)
        result = lean(path)
        if result.returncode != 1 or diagnostic not in result.stdout:
            raise SystemExit(result.stdout)
        print("반례 확인", unit, diagnostic)
