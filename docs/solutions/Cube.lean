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
  constructor
  · intro h; cases h; assumption
  · exact Forms.poly

theorem operator_iff : Forms c .box .box ↔ c.operator = true := by
  constructor
  · intro h; cases h; assumption
  · exact Forms.operator

theorem family_iff : Forms c .star .box ↔ c.family = true := by
  constructor
  · intro h; cases h; assumption
  · exact Forms.family

theorem operatorOnly : Forms ⟨false,true,false⟩ .box .box ∧ ¬ Forms ⟨false,true,false⟩ .box .star :=
  ⟨.operator rfl, fun h => by cases poly_iff.mp h⟩

end Cube
