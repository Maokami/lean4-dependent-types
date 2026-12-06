theorem operatorOnly : Forms ⟨false,true,false⟩ .box .box ∧ ¬ Forms ⟨false,true,false⟩ .box .star := by
  constructor
  · exact Forms.operator rfl
  · intro h; cases poly_iff.mp h
