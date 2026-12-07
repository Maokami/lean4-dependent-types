theorem betaBit (h : HasType [] (.app (.lam .bit (.var 0)) (.lit true)) .bit) : HasType [] (.lit true) .bit := by
  exact HasType.lit
