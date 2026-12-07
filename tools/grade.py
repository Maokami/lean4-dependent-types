"""Check a learner's declarations with the same public contracts used in CI."""
import argparse
from prepare import compile_module, prepare
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CONTRACTS = {
    "Soundness": """
open Core
example : familyCtx = [.univ 0, .pi (.univ 0) (.pi (.univ 0) (.var 1))] := rfl
example : familyUse = E.app (.var 1) (.var 0) := rfl
example : inferCore 16 2 [.var 0] (.univ 0) = .error .mismatch := rejectContext
example : instantiate (.pi (.univ 0) (.var 1)) (.var 2) ≠ .pi (.univ 0) (.var 2) := wrongSubstitution
example : inferCore 24 2 familyCtx familyUse = .ok (.pi (.univ 0) (.var 1)) := freeResult
example : checkCore 16 2 [] (.univ 0) (.univ 0) = .error .mismatch := rejectUniverse
example : checkCore 16 2 [.name 0] (.var 0) (.univ 1) = .error .mismatch := rejectConversion
example (h : inferCore d k Γ t = .ok A) : WF Path Γ ∧ Has Path Γ t A := inferSound h
example (h : checkCore d k Γ t A = .ok ()) : WF Path Γ ∧ (∃ i, Has Path Γ A (.univ i)) ∧ Has Path Γ t A := checkSound h
example : ¬ WF Path [.var 0] := badContext
example : ¬ Has Path [] (.univ 0) (.univ 0) := noSelf 0
example : ¬ Join Path (.name 0) (.univ 1) := badConversion
example : checkCore 24 2 familyCtx familyUse (.pi (.univ 0) (.var 0)) = .error .mismatch := rejectCapture
""",
    "Checker": """
open Core
example (k : Nat) (t : E) : Result {u // Path t u} := head k t
example (k : Nat) (a b : E) : Result (PLift (Join Path a b)) := compareHeads k a b
example (d k : Nat) (Γ : List E) : Result (PLift (WF Path Γ)) := context d k Γ
example (Γ : List E) (t : E) : Synth Γ t = {A // Has Path Γ t A} := rfl
example (Γ : List E) (A : E) : Classifies Γ A = {i // Has Path Γ A (.univ i)} := rfl
example (d k : Nat) (Γ : List E) (t : E) : Result (Synth Γ t) := synth d k Γ t
example (d k : Nat) (Γ : List E) (t A : E) : Result (PLift (Has Path Γ t A)) := checks d k Γ t A
example (d k : Nat) (Γ : List E) (A : E) : Result (Classifies Γ A) := classify d k Γ A
example (d k : Nat) : context d k [] = .ok ⟨.nil⟩ := rfl
example (d k : Nat) (Γ : List E) (A : E) : context d k (A :: Γ) = (do
    let wf ← context d k Γ
    let ⟨_, h⟩ ← classify d k Γ A
    pure ⟨.cons wf.down h⟩) := rfl
example (i : Nat) : head 0 (.univ i) = .ok ⟨.univ i, .refl⟩ := rfl
example : head 0 (.name 0) = .error .exhausted := rfl
example (d k : Nat) (Γ : List E) (t : E) : inferCore d k Γ t = (do
    let _ ← context d k Γ
    let ans ← synth d k Γ t
    pure ans.val) := rfl
example (d k : Nat) (Γ : List E) (t A : E) : checkCore d k Γ t A = (do
    let _ ← context d k Γ
    let _ ← classify d k Γ A
    let _ ← checks d k Γ t A
    pure ()) := rfl
example (i k : Nat) : inferCore 4 k [] (.univ i) = .ok (.univ (i+1)) := rfl
example (k : Nat) (t : E) : inferCore 0 k [] t = .error .exhausted := rfl
example : inferCore 16 2 [.var 0] (.univ 0) = .error .mismatch := rfl
example : checkCore 16 2 [.var 0] (.univ 0) (.univ 1) = .error .mismatch := rfl
example : inferCore 16 2 [.pi (.univ 1) (.var 0)] (.app (.var 0) (.univ 5)) = .error .mismatch := rfl
example : checks 16 2 [] (.lam (.var 0)) (.pi (.var 0) (.var 0)) = .error .mismatch := rfl
example : checkCore 12 1 [.name 0] (.var 0) (.univ 0) = .ok () := aliasAccepted
example : checkCore 12 0 [.name 0] (.var 0) (.univ 0) = .error .exhausted := aliasExhausted
example : inferCore 16 2 [.pi (.univ 1) (.var 0)] (.app (.var 0) (.univ 0)) = .ok (.univ 0) := piResult
example : checkCore 16 2 [] (.lam (.var 0)) (.pi (.univ 0) (.univ 0)) = .ok () := rfl
example : inferCore 16 2 [] (.lam (.var 0)) = .error .mismatch := rfl
""",
    "Universes": """
open Core
example (p : Path (.univ i) v) : v = .univ i := univNormal p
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
    "Signals": None,  # Checked against reference declarations in DeclarationAudit.lean.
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
    "Normalization": "theorem fundamental",
    "SystemF": "theorem universal",
    "Cube": "theorem poly_iff",
    "Products": "theorem sampleCtx",
    "Conversion": "theorem aliasBeta",
    "Checker": "def head",
    "Binding": "def liftRen",
    "Typing": "theorem bitId",
    "Safety": "theorem progressAux",
}


def fixed_header(unit):
    starter = (ROOT / "docs/start" / (unit + ".lean")).read_text(encoding="utf-8")
    fixed, marker, _ = starter.partition(FIXED_PREFIX[unit])
    if not marker:
        raise ValueError(f"{unit}: 시작 파일에서 고정 머리말 경계를 찾을 수 없습니다")
    return fixed


def fixed_header_ok(unit, submission):
    if unit not in FIXED_PREFIX:
        return True
    fixed = fixed_header(unit)
    if submission.startswith(fixed.rstrip("\n") + "\n"):
        return True
    print(f"{unit}의 고정 정의 머리말을 시작 파일 그대로 두세요.")
    return False


def audit_module(unit, module, folder, env):
    checkpoint = ROOT / "tools/checkpoints" / (unit + ".lean")
    if unit in FIXED_PREFIX:
        reference = Path(folder) / "WorkbookReference.lean"
        if unit == "Signals":
            # This chapter also compares theorem signatures against the reference.
            reference.write_bytes((ROOT / "docs/solutions/Signals.lean").read_bytes())
        else:
            reference.write_text(fixed_header(unit), encoding="utf-8")
        compile_module(reference, Path(folder), env)
        result = subprocess.run(
            ["lean", "--run", str(ROOT / "tools/DeclarationAudit.lean"), unit, module],
            cwd=ROOT, env=env,
        )
        if result.returncode or (unit == "Signals" and not checkpoint.exists()):
            return result.returncode
    audit = Path(folder) / "WorkbookCheck.lean"
    script = (ROOT / "tools/Audit.lean").read_text(encoding="utf-8").replace("Submission", module)
    contract = CONTRACTS[unit] or ""
    if checkpoint.exists():
        contract += "\n" + checkpoint.read_text(encoding="utf-8")
    audit.write_text(script + "\n" + contract, encoding="utf-8")
    return subprocess.run(["lean", str(audit)], cwd=ROOT, env=env).returncode


def grade(unit, source, checker=None):
    submission = source.read_text(encoding="utf-8")
    if not fixed_header_ok(unit, submission):
        return 1
    with tempfile.TemporaryDirectory() as folder:
        if checker is not None:
            print(f"19장 제출 검사기와 함께 채점: {checker}", flush=True)
            snapshot = Path(folder) / "Checker.lean"
            snapshot.write_bytes(checker.read_bytes())
            checker = snapshot
            if not fixed_header_ok("Checker", checker.read_text(encoding="utf-8")):
                return 1
        elif unit == "Soundness":
            print("20장 단독 채점: 기준 Checker 사용", flush=True)
        try:
            env = prepare(unit, Path(folder), checker)
        except subprocess.CalledProcessError as error:
            return error.returncode
        if checker is not None:
            status = audit_module("Checker", "Checker", folder, env)
            if status:
                return status
        path = Path(folder) / "Submission.lean"
        path.write_text(submission, encoding="utf-8")
        result = subprocess.run(
            ["lean", "--root", folder, "-o", str(path.with_suffix(".olean")), str(path)], cwd=ROOT, env=env
        )
        if result.returncode:
            return result.returncode
        return audit_module(unit, "Submission", folder, env)


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8", errors="surrogateescape")
    parser = argparse.ArgumentParser()
    parser.add_argument("unit", choices=CONTRACTS)
    parser.add_argument("source", type=Path)
    parser.add_argument("--checker", type=Path, help="20장과 함께 검증할 19장 제출 파일")
    args = parser.parse_args()
    if args.checker is not None and args.unit != "Soundness":
        parser.error("--checker는 Soundness와 함께 사용하세요")
    status = grade(args.unit, args.source, args.checker)
    print("통과" if status == 0 else "실패", args.unit)
    raise SystemExit(status)
