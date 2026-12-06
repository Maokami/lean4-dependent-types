theorem renameAcrossBinder : rename Nat.succ (.lam .bit (.app (.var 0) (.var 1))) = .lam .bit (.app (.var 0) (.var 2)) := by
  rfl
