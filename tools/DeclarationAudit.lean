import Lean

open Lean

private def requireLocal (env : Environment) (moduleIdx : ModuleIdx) (name : Name) :
    IO ConstantInfo := do
  let some decl := env.find? name
    | throw <| IO.userError s!"제출 선언 누락: {name}"
  unless env.getModuleIdxFor? name == some moduleIdx do
    throw <| IO.userError s!"제출 파일에서 선언해야 합니다: {name}"
  return decl

-- Binder names can be fresh in compiler-generated auxiliary inductives.
-- Keep binder kinds (e.g. implicit arguments) when comparing the expressions.
private def anonymousBinders : Expr → Expr
  | .forallE _ d b i => .forallE .anonymous (anonymousBinders d) (anonymousBinders b) i
  | .lam _ d b i => .lam .anonymous (anonymousBinders d) (anonymousBinders b) i
  | .letE _ t v b nd => .letE .anonymous (anonymousBinders t) (anonymousBinders v) (anonymousBinders b) nd
  | .app f a => .app (anonymousBinders f) (anonymousBinders a)
  | .mdata _ b => anonymousBinders b
  | .proj n i b => .proj n i (anonymousBinders b)
  | e => e

private def sameType (a b : Expr) := Expr.equal (anonymousBinders a) (anonymousBinders b)

private def checkInductives (reference submitted : Environment) (refIdx subIdx : ModuleIdx) :
    IO Unit := do
  for name in reference.header.moduleData[refIdx]!.constNames do
    let some (.inductInfo expected) := reference.find? name | continue
    -- InductiveVal includes the type, parameters, indices, mutual group and ordered constructors.
    let .inductInfo actual ← requireLocal submitted subIdx name
      | throw <| IO.userError s!"고정 귀납형 누락: {name}"
    unless actual == expected && sameType actual.type expected.type do
      throw <| IO.userError s!"고정 귀납형 선언 불일치: {name}"
    for ctor in expected.ctors do
      let some (.ctorInfo original) := reference.find? ctor
        | throw <| IO.userError s!"기준 생성자 누락: {ctor}"
      let .ctorInfo candidate ← requireLocal submitted subIdx ctor
        | throw <| IO.userError s!"고정 생성자 누락: {ctor}"
      unless candidate == original && sameType candidate.type original.type do
        throw <| IO.userError s!"고정 생성자 타입 불일치: {ctor}"

private def checkSignals (reference submitted : Environment) (idx : ModuleIdx) : IO Unit := do
  for name in #[`Signals.firstTick, `Signals.lastTick, `Signals.literalStops,
                `Signals.noShortcut, `Signals.deterministic] do
    let some expected := reference.find? name
      | throw <| IO.userError s!"기준 선언 누락: {name}"
    let actual ← requireLocal submitted idx name
    unless actual.levelParams.isEmpty &&
           Kernel.isDefEqGuarded submitted {} actual.type expected.type do
      throw <| IO.userError s!"선언 타입 불일치: {name}"
  let audit : CoreM Unit := do
    for name in submitted.header.moduleData[idx]!.constNames do
      for ax in ← collectAxioms name do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "{name} 선언이 허용되지 않은 공리 {ax}에 의존합니다"
  audit.toIO' {fileName := "DeclarationAudit", fileMap := default} {env := submitted}

def main (args : List String) : IO Unit := do
  let [unit, moduleName] := args | throw <| IO.userError "장 이름과 제출 모듈 이름이 필요합니다"
  initSearchPath (← findSysroot)
  let reference ← importModules #[{module := `WorkbookReference}] {} (loadExts := false)
  let submitted ← importModules #[{module := moduleName.toName}] {} (loadExts := false)
  let some refIdx := reference.getModuleIdx? `WorkbookReference
    | throw <| IO.userError "기준 모듈을 찾을 수 없습니다"
  let some subIdx := submitted.getModuleIdx? moduleName.toName
    | throw <| IO.userError "제출 모듈을 찾을 수 없습니다"
  checkInductives reference submitted refIdx subIdx
  if unit == "Signals" then checkSignals reference submitted subIdx
