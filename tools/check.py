"""Run the book's examples and check each intended failure in isolation."""
import subprocess
import sys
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
from prepare import compile_module, prepare

for unit in CONTRACTS:
    solution = ROOT / "docs/solutions" / (unit + ".lean")
    if grade(unit, solution):
        raise SystemExit(f"풀이 실패: {unit}")
    if grade(unit, ROOT / "docs/start" / solution.name) == 0:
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

# Regression cases for the assessor itself, including the universal lookup contract.
def expect_grade(unit, source, success, diagnostic=""):
    with tempfile.TemporaryDirectory() as folder:
        trial = Path(folder) / "Trial.lean"
        trial.write_text(source)
        result = subprocess.run(
            [sys.executable, str(ROOT / "tools/grade.py"), unit, str(trial)],
            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
    if (result.returncode == 0) != success or diagnostic not in result.stdout:
        raise SystemExit(f"{unit} 채점 회귀\n{result.stdout}")


bound = (ROOT / "docs/solutions/Bound.lean").read_text()
lookup = bound.split("theorem lookup_some", 1)[0]
expect_grade("Bound", lookup, False, "lookup_some")
expect_grade("Bound", bound.replace("(checkedSlot n i).map xs.get", "xs.toList[0]?"),
             False, "unsolved goals")
alternative = bound.replace("(checkedSlot n i).map xs.get", "xs.toList[i]?")
alternative = alternative.replace("  simp [lookupStamp, h]",
                                  "  rw [← checked_value h]\n  simp [lookupStamp, p.isLt, Vector.get]")
expect_grade("Bound", alternative, True)
cases_source = (ROOT / "docs/solutions/Cases.lean").read_text()
for wrong_name in ("acceptRecords", "admit"):
    expect_grade("Cases", cases_source.replace("acceptRecord", wrong_name),
                 False, "Unknown identifier `acceptRecord`")
record = "(record : Seal ∧ (Barcode ∨ Signed))"
stamp = "(stamp : Barcode → Signed)"
swapped = cases_source.replace(f"{record} {stamp}", f"{stamp} {record}")
expect_grade("Cases", swapped, False, "acceptRecord record")
cases_term = cases_source.split(" := by")[0] + " := ⟨record.1, record.2.elim stamp id⟩"
cases_term += "\n\n" + cases_source[cases_source.index("theorem signedReceipt"):]
expect_grade("Cases", cases_term, True)
print("2장 계약 확인: 대안 증명 통과, 정리 이름·인자 순서 오류 거절")
expect_grade("Cases", cases_source.replace("theorem acceptRecord", "axiom acceptRecord")
             .split(" := by")[0], False, "허용되지 않은 공리")
for assumption, culprit in [("axiom helper : False", "helper"),
                            ("private theorem helper : False := by sorry", "sorryAx")]:
    prefix = assumption + "\nprivate theorem indirect : False := helper\n"
    expect_grade("Cases", prefix + cases_source.split(" := by")[0] + " := indirect.elim\n",
                 False, culprit)
print("채점 회귀 통과: 대안 조회, 다른 칸 조회, 합성 정리 누락, 직접·간접 공리와 sorry")

signals = (ROOT / "docs/solutions/Signals.lean").read_text()
expect_grade("Signals", signals.replace("exact .test .no", "apply Step.test\n  exact Step.no"), True)
# Ordinary submissions exercise the independent declaration and axiom checks.
alternative = signals.replace("exact .test .no", "-- syntax and macro are also ordinary comment words\n  exact Step.test Step.no")
expect_grade("Signals", alternative.replace("\n", "\r\n"), True)
expect_grade("Signals", signals.replace("theorem lastTick", "theorem anotherTick"),
             False, "제출 선언 누락: Signals.lastTick")
expect_grade("Signals", signals.replace("Step middle (.lit false) := by\n  exact .yes",
                                         "True := by\n  trivial"),
             False, "선언 타입 불일치: Signals.lastTick")
expect_grade("Signals", signals.replace("  exact .test .no", "  sorry"), False, "sorryAx")
expect_grade("Signals", signals.replace("theorem firstTick",
                                         "axiom assumed : Step probe middle\ntheorem firstTick")
             .replace("exact .test .no", "exact assumed"), False, "Signals.assumed")
expect_grade("Signals", signals.replace("(.lit true)\n\ntheorem firstTick",
                                         "(.lit true) -- changed header line\n\ntheorem firstTick"),
             False, "고정 정의")
for changed in [signals.replace("def probe :=", "def probe := Term.gate (.lit true) (.lit false) (.lit true)\ndef previous :="),
                signals.replace("| yes : Step", "| shortcut : Step probe (.lit false)\n  | yes : Step")]:
    expect_grade("Signals", changed, False, "고정 정의")
print("Signals 고정 입력·규칙 교체 거절, 대안 유도 통과")

binding = (ROOT / "docs/solutions/Binding.lean").read_text()
begin = binding.index("def liftRen")
end = binding.index("def rename", begin)
for body in ["ρ", "id"]:
    changed = binding[:begin] + f"def liftRen (ρ : Nat → Nat) : Nat → Nat := {body}\n\n" + binding[end:]
    expect_grade("Binding", changed, False)
for body in [
    "by\n  intro i\n  cases i with\n  | zero => exact 0\n  | succ j => exact ρ j + 1",
    "fun i => Nat.casesOn i 0 (fun j => ρ j + 1)",
    "fun i => if i = 0 then 0 else ρ (i - 1) + 1",
    "fun i => match i with | .zero => 0 | .succ j => .succ (ρ j)",
]:
    alternative = binding[:begin] + f"def liftRen (ρ : Nat → Nat) : Nat → Nat := {body}\n\n" + binding[end:]
    expect_grade("Binding", alternative, True)
typing = (ROOT / "docs/solutions/Typing.lean").read_text()
expect_grade("Typing", typing.replace("(A :: Γ)", "(Γ ++ [A])"), False, "고정 정의")
print("바인더 renaming 두 변이와 문맥 방향 교체 거절, 대안 정의 통과")

# A chapter-20 proof can use auxiliary lemmas from the learner's chapter 19.
with tempfile.TemporaryDirectory() as folder:
    checker = Path(folder) / "TrialChecker.lean"
    proof = Path(folder) / "TrialSoundness.lean"
    checker.write_text((ROOT / "docs/solutions/Checker.lean").read_text() +
                       "\ntheorem myUniverse : Core.inferCore 4 0 [] (.univ 2) = .ok (.univ 3) := rfl\n")
    proof.write_text((ROOT / "docs/solutions/Soundness.lean").read_text() +
                     "\nexample : Core.Has Core.Path [] (.univ 2) (.univ 3) := (Core.inferSound myUniverse).2\n")
    if grade("Soundness", proof, checker):
        raise SystemExit("19장 제출을 불러오는 20장 채점 실패")

for unit, declaration in [("Normalization", "def Good"), ("SystemF", "def Scoped"),
                          ("Cube", "inductive Forms"), ("Products", "inductive WF"),
                          ("Conversion", "inductive Path")]:
    solution = (ROOT / "docs/solutions" / (unit + ".lean")).read_text()
    expect_grade(unit, solution.replace(declaration, declaration + "Changed", 1),
                 False, "고정 정의")
soundness = (ROOT / "docs/solutions/Soundness.lean").read_text()
expect_grade("Soundness", soundness.replace("theorem freeResult", "theorem otherResult"),
             False, "freeResult")

# Exercise the schema comparator independently of worksheets and proof obligations.
with tempfile.TemporaryDirectory() as folder:
    directory = Path(folder)
    env = prepare("Cube", directory)
    reference = directory / "WorkbookReference.lean"
    schema = "inductive Reading where\n  | count (n : Nat)\n  | empty\n"
    reference.write_text(schema)
    compile_module(reference, directory, env)
    candidate = directory / "Candidate.lean"
    for source, diagnostic in [
        (schema + "def exampleReading := Reading.count 3\n", ""),
        (schema.replace("  | empty\n", ""), "고정 귀납형 선언 불일치: Reading"),
        (schema + "  | unknown\n", "고정 귀납형 선언 불일치: Reading"),
        (schema.replace("(n : Nat)", "{n : Nat}"), "고정 생성자 타입 불일치: Reading.count"),
        (schema.replace("(n : Nat)", "(n : Bool)"), "고정 생성자 타입 불일치: Reading.count"),
    ]:
        candidate.write_text(source)
        compile_module(candidate, directory, env)
        result = subprocess.run(
            ["lean", "--run", str(ROOT / "tools/DeclarationAudit.lean"), "Fixture", "Candidate"],
            cwd=ROOT, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        if (result.returncode == 0) != (not diagnostic) or diagnostic not in result.stdout:
            raise SystemExit("귀납형 대조 실패\n" + result.stdout)
print("귀납형 대조 통과: 같은 선언 수용, 생성자 추가·누락·인자 타입 변경 거절")


# Each fixture supplies a second proof of the worksheet's final named theorem.
for fixture in sorted((ROOT / "tools/checkpoint_tests").glob("*.lean")):
    unit = fixture.stem
    alternative = fixture.read_text()
    name = alternative.split()[1]
    complete = (ROOT / "docs/solutions" / fixture.name).read_text()
    prefix, declaration, tail = complete.partition("theorem " + name + " ")
    if not declaration:
        raise ValueError(f"{unit}: 기준 풀이에서 {name}을 찾을 수 없습니다")
    proof, end, namespace = tail.partition("\nend ")
    suffix = end + namespace
    signature = proof.split(" :=", 1)[0]
    expect_grade(unit, prefix + suffix, False, "확인 정리 누락")
    expect_grade(unit, prefix + declaration + signature + " := by sorry\n" + suffix, False, "sorryAx")
    expect_grade(unit, prefix + declaration + ": True := trivial\n" + suffix, False, "확인 정리 타입 불일치")
    expect_grade(unit, prefix + alternative + suffix, True)
