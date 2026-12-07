namespace Cube

inductive SortTag where | star | box deriving DecidableEq
structure Axes where
  poly : Bool
  operator : Bool
  family : Bool

inductive Forms (cfg : Axes) : SortTag → SortTag → Prop where
  | simple : Forms cfg .star .star
  | poly : cfg.poly = true → Forms cfg .box .star
  | operator : cfg.operator = true → Forms cfg .box .box
  | family : cfg.family = true → Forms cfg .star .box

theorem poly_iff : Forms c .box .star ↔ c.poly = true := by
  skip

theorem operator_iff : Forms c .box .box ↔ c.operator = true := by
  skip

theorem family_iff : Forms c .star .box ↔ c.family = true := by
  skip

-- 확인 문제 · operator만 켰을 때 box에서 box로 가는 곱과 box에서 star로 가는 곱 중 어느 쪽이 가능한가?
theorem operatorOnly : Forms ⟨false,true,false⟩ .box .box ∧ ¬ Forms ⟨false,true,false⟩ .box .star := by
  skip

end Cube
