open Workbook

axiom expectedCheckpoint : HasType [] (.app (.lam .bit (.var 0)) (.lit true)) .bit

run_cmd checkCheckpoint `Workbook.applyBitId `expectedCheckpoint
