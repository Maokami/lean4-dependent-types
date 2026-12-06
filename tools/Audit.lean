import Lean
import Submission

open Lean in
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `Submission
    | throwError "제출 모듈을 찾을 수 없습니다"
  for decl in env.header.moduleData[idx]!.constNames do
    for ax in ← collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} 선언이 허용되지 않은 공리 {ax}에 의존합니다"

-- The specification is elaborated in this audit module, outside the submission.
open Lean in
def checkCheckpoint (name spec : Name) : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let some actual := env.find? name | throwError "확인 정리 누락: {name}"
  unless env.getModuleIdxFor? name == env.getModuleIdx? `Submission do
    throwError "제출 파일에 필요한 확인 정리: {name}"
  let some expected := env.find? spec | throwError "확인 정리 명세 누락: {spec}"
  unless actual.levelParams.isEmpty && Kernel.isDefEqGuarded env {} actual.type expected.type do
    throwError "확인 정리 타입 불일치: {name}"
