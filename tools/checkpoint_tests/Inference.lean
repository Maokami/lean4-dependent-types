theorem mixedBranches : infer [] (.gate (.lit false) (.lam .bit (.var 0)) (.lit true)) = none := by
  rfl
