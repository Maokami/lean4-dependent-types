theorem applyBitId : HasType [] (.app (.lam .bit (.var 0)) (.lit true)) .bit := by
  exact HasType.app bitId HasType.lit
