open Workbook

axiom expectedCheckpoint : rename Nat.succ (.lam .bit (.app (.var 0) (.var 1))) = .lam .bit (.app (.var 0) (.var 2))

run_cmd checkCheckpoint `Workbook.renameAcrossBinder `expectedCheckpoint
