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
