"""Check a learner's declarations with the same public contracts used in CI."""
import argparse
from prepare import prepare
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CONTRACTS = {
    "Soundness": """
open Core
example (h : inferCore d k Γ t = .ok A) : WF Path Γ ∧ Has Path Γ t A := inferSound h
example (h : checkCore d k Γ t A = .ok ()) : WF Path Γ ∧ (∃ i, Has Path Γ A (.univ i)) ∧ Has Path Γ t A := checkSound h
example : ¬ WF Path [.var 0] := badContext
example : ¬ Has Path [] (.univ 0) (.univ 0) := noSelf 0
example : ¬ Join Path (.name 0) (.univ 1) := badConversion
example : checkCore 24 2 familyCtx familyUse (.pi (.univ 0) (.var 0)) = .error .mismatch := rejectCapture
""",
    "Checker": """
open Core
example : checkCore 12 1 [.name 0] (.var 0) (.univ 0) = .ok () := aliasAccepted
example : checkCore 12 0 [.name 0] (.var 0) (.univ 0) = .error .exhausted := aliasExhausted
example : inferCore 16 2 [.pi (.univ 1) (.var 0)] (.app (.var 0) (.univ 0)) = .ok (.univ 0) := piResult
example : checkCore 16 2 [] (.lam (.var 0)) (.pi (.univ 0) (.univ 0)) = .ok () := rfl
example : inferCore 16 2 [] (.lam (.var 0)) = .error .mismatch := rfl
""",
    "Universes": """
open Core
example : Has Path [] (.univ i) (.univ (i+1)) := higher
example : ¬ Has Path Γ (.univ i) (.univ i) := noSelf i
example (h : Join Path (.univ i) (.univ j)) : i = j := apart h
""",
    "Conversion": """
open Core
example : Path (.app (.lam (.var 0)) (.name 0)) (.univ 0) := aliasBeta
example : ¬ Red (.name 1) u := opaqueName
example (h : Has Path Γ t (.name 0)) : Has Path Γ t (.univ 0) := changeType h
example : E.name 0 ≠ E.univ 0 := syntaxDiffers
""",
    "Products": """
open Core
example : WF Eq [.var 0,.univ 0] := sampleCtx
example (h : Has R Γ f (.pi A (.var 0))) (k : Has R Γ a A) : Has R Γ (.app f a) a := dependentApp h k
example : instantiate (.pi (.univ 0) (.var 1)) (.var 2) = .pi (.univ 0) (.var 3) := captureBoundary
example : Has Eq [] (.pi (.univ 0) (.univ 0)) (.univ 1) := identityFamily
example : Has Eq [] (.lam (.var 0)) (.pi (.univ 0) (.univ 0)) := identityTerm
""",
    "Cube": """
open Cube
example : Forms c .box .star ↔ c.poly = true := poly_iff
example : Forms c .box .box ↔ c.operator = true := operator_iff
example : Forms c .star .box ↔ c.family = true := family_iff
example : Forms ⟨true,false,false⟩ .box .star := .poly rfl
example : ¬ Forms ⟨true,false,false⟩ .star .box := by intro h; cases family_iff.mp h
""",
    "SystemF": """
open Poly
example : Has 0 [] polyId (.all (.arr (.var 0) (.var 0))) := universal
example : Has 0 [] (.tapp polyId .bit) (.arr .bit .bit) := specialized
example {T} : ¬ Has 0 [] (.tapp polyId (.var 0)) T := unbound
""",
    "Normalization": """
open Workbook
example (h : HasType [] t A) : ∃ v, Steps t v ∧ Value v := normalize h
example (h : HasType Γ t A) (σ : Nat → Tm) (env : ∀ {i T}, Γ[i]? = some T → Good T (σ i)) : Good A (subst σ t) := fundamental h σ env
example : ¬ Halts (.var 0) := by
  rintro ⟨_, ss, v⟩
  cases ss with
  | refl => cases v
  | next s _ => cases s
""",
    "Inference": """
open Workbook
example : infer Γ e = some A ↔ HasType Γ e A := infer_iff
example : infer [] (.lam .bit (.var 0)) = some (.arr .bit .bit) := rfl
example : infer [] (.app (.lit true) (.lit false)) = none := rfl
example : infer [] (.gate (.lit true) (.lit false) (.lam .bit (.var 0))) = none := rfl
""",
    "Safety": """
open Workbook
example (h : HasType [] e A) : Value e ∨ ∃ u, Step e u := progress h
example (s : Step e u) (h : HasType Γ e A) : HasType Γ u A := preservation s h
example (s : Steps e v) (h : HasType [] e A) : Value v ∨ ∃ u, Step v u := safe s h
example : Step (.app (.lam .bit (.var 0)) (.lit true)) (.lit true) := .beta .lit
example : ¬ (Value (.var 0) ∨ ∃ u, Step (.var 0) u) := by
  rintro (v | ⟨u, s⟩)
  · cases v
  · cases s
""",
    "Transport": """
open Workbook
example (Γ Δ : Ctx) (ρ : Nat → Nat) :
    RenOK Γ Δ ρ = (∀ {i A}, Γ[i]? = some A → Δ[ρ i]? = some A) := rfl
example (Γ Δ : Ctx) (σ : Nat → Tm) :
    SubOK Γ Δ σ = (∀ {i A}, Γ[i]? = some A → HasType Δ (σ i) A) := rfl
example (h : HasType Γ e A) (k : RenOK Γ Δ ρ) : HasType Δ (rename ρ e) A := renames h k
example (h : HasType Γ e A) : HasType (B :: Γ) (rename Nat.succ e) A := weaken h
example (h : HasType Γ e A) (k : SubOK Γ Δ σ) : HasType Δ (subst σ e) A := substitutes h k
example (h : HasType (A :: Γ) b B) (k : HasType Γ a A) : HasType Γ (subst (plug a) b) B := betaType h k
example : HasType [.arr .bit .bit, .bit] (.var 1) .bit := weaken (HasType.var (i := 0) (by rfl))
example : ¬ HasType [.arr .bit .bit, .bit] (.var 0) .bit := by intro h; cases h with | var h => cases h
""",
    "Typing": """
open Workbook
example : HasType [] (.lam .bit (.var 0)) (.arr .bit .bit) := bitId
example {A} : ¬ HasType [] (.var 0) A := emptyVar
example (h : HasType Γ (.app f a) B) : ∃ A, HasType Γ f (.arr A B) ∧ HasType Γ a A := app_inv h
""",
    "Binding": """
open Workbook
example (ρ : Nat → Nat) : liftRen ρ 0 = 0 := by first | rfl | simp [liftRen]
example (ρ : Nat → Nat) (i : Nat) : liftRen ρ (i+1) = ρ i + 1 := by first | rfl | simp [liftRen]
example : rename Nat.succ (.lam .bit (.var 0)) = .lam .bit (.var 0) := rfl
example (t : Tm) : rename id t = t := rename_id t
example : subst (plug (.var 0)) (.lam .bit (.var 1)) = .lam .bit (.var 1) := free_stays_free
example : subst (plug (.lit true)) (.lam .bit (.var 0)) = .lam .bit (.var 0) := rfl
example : subst (plug (.var 2)) (.lam .bit (.var 1)) ≠ .lam .bit (.var 2) := by decide
""",
    "Signals": None,  # Checked against reference declarations in SignalsAudit.lean.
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


FIXED_PREFIX = {
    "Signals": "theorem firstTick",
    "Binding": "def liftRen",
    "Typing": "theorem bitId",
    "Safety": "theorem progressAux",
}


def grade(unit, source):
    submission = source.read_text()
    if unit in FIXED_PREFIX:
        starter = (ROOT / "docs/start" / (unit + ".lean")).read_text()
        fixed, _, _ = starter.partition(FIXED_PREFIX[unit])
        header = fixed.rstrip("\n").split("\n")
        if submission.split("\n", len(header))[:len(header)] != header:
            print(f"{unit}의 고정 정의 머리말을 시작 파일 그대로 두세요.")
            return 1
    with tempfile.TemporaryDirectory() as folder:
        env = prepare(unit, Path(folder))
        path = Path(folder) / "Submission.lean"
        path.write_text(submission)
        result = subprocess.run(
            ["lean", "--root", folder, "-o", str(path.with_suffix(".olean")), str(path)], cwd=ROOT, env=env
        )
        if result.returncode:
            return result.returncode
        if unit == "Signals":
            reference = ROOT / "docs/solutions/Signals.lean"
            subprocess.run(
                ["lean", "--root", str(reference.parent), "-o", str(Path(folder) / "Signals.olean"),
                 str(reference)], cwd=ROOT, check=True,
            )
            return subprocess.run(
                ["lean", "--run", str(ROOT / "tools/SignalsAudit.lean")], cwd=ROOT, env=env,
            ).returncode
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
