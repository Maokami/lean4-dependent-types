"""Check a learner's declarations with the same public contracts used in CI."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CONTRACTS = {
    "Signals": """
open Signals
example : Step probe middle := firstTick
example : Step middle (.lit false) := lastTick
example {b u} : ¬ Step (.lit b) u := literalStops
example : ¬ Step probe (.lit false) := noShortcut
example {t u v} : Step t u → Step t v → u = v := deterministic
""",
    "FirstProof": """
example {A B C : Prop} : (B → C) → (A → B) → A → C := dispatchTerm
example {A B C : Prop} : (B → C) → (A → B) → A → C := dispatchSteps
""",
    "Cases": """
example {A B C : Prop} (record : A ∧ (B ∨ C)) (stamp : B → C) : A ∧ C :=
  acceptRecord record stamp
""",
    "Equal": """
example (i j : Nat) (h : i = j) : afterLabel i = afterLabel j := sameLabel i j h
example : afterLabel 30 = 31 := rfl
""",
    "Induction": """
example : labels [9, 9, 0] = 3 := rfl
example : labels [] = 0 := rfl
example (a b : List Nat) : labels (a ++ b) = labels a + labels b := labels_join a b
""",
    "Slots": """
example : lastSlot.val = 2 := rfl
example : newLast.val = 3 := rfl
example : readStamp stamps lastSlot = 47 := rfl
example : readStamp longer newLast = 59 := rfl
""",
    "Bound": """
example {n i : Nat} {p : Fin n} (h : checkedSlot n i = some p) : p.val = i := checked_value h
example {n i : Nat} (h : i < n) : ∃ p, checkedSlot n i = some p := checked_exists h
example (n i : Nat) : checkedSlot n i = none ↔ n ≤ i := checked_none n i
example {α : Type} {n i : Nat} (xs : Vector α n) {p : Fin n} (h : checkedSlot n i = some p) :
    lookupStamp xs i = some (xs.get p) := lookup_some xs h
example : lookupStamp #v["a", "b"] 1 = some "b" := rfl
example : lookupStamp #v["a", "b"] 2 = none := rfl
example : lookupStamp (#v[] : Vector Bool 0) 0 = none := rfl
""",
}


def grade(unit, source):
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "Submission.lean"
        path.write_text(source.read_text())
        result = subprocess.run(
            ["lean", "--root", folder, "-o", str(path.with_suffix(".olean")), str(path)], cwd=ROOT
        )
        if result.returncode:
            return result.returncode
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(filter(None, [folder, env.get("LEAN_PATH")]))
        audit = Path(folder) / "WorkbookCheck.lean"
        audit.write_text((ROOT / "tools/Audit.lean").read_text() + "\n" + CONTRACTS[unit])
        return subprocess.run(["lean", str(audit)], cwd=ROOT, env=env).returncode


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("unit", choices=CONTRACTS)
    parser.add_argument("source", type=Path)
    args = parser.parse_args()
    status = grade(args.unit, args.source)
    print("통과" if status == 0 else "실패", args.unit)
    raise SystemExit(status)
