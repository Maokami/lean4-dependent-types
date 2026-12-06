import Lean

open Lean

-- Both modules use the same object-language names in separate environments.
-- Only this file supplies syntax to the checker.
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let reference ← importModules #[{module := `Signals}] {} (loadExts := false)
  let submitted ← importModules #[{module := `Submission}] {} (loadExts := false)
  let some idx := submitted.getModuleIdx? `Submission
    | throw <| IO.userError "제출 모듈을 찾을 수 없습니다"
  for name in #[`Signals.firstTick, `Signals.lastTick, `Signals.literalStops,
                `Signals.noShortcut, `Signals.deterministic] do
    let some expected := reference.find? name
      | throw <| IO.userError s!"기준 선언 누락: {name}"
    let some actual := submitted.find? name
      | throw <| IO.userError s!"제출 선언 누락: {name}"
    unless submitted.getModuleIdxFor? name == some idx do
      throw <| IO.userError s!"제출 파일에서 선언해야 합니다: {name}"
    unless actual.levelParams.isEmpty &&
           Kernel.isDefEqGuarded submitted {} actual.type expected.type do
      throw <| IO.userError s!"선언 타입 불일치: {name}"
  -- Keep the workbook's whole-submission axiom rule, including private helpers.
  let audit : CoreM Unit := do
    for name in submitted.header.moduleData[idx]!.constNames do
      for ax in ← collectAxioms name do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "{name} 선언이 허용되지 않은 공리 {ax}에 의존합니다"
  audit.toIO' {fileName := "SignalsAudit", fileMap := default} {env := submitted}
