open Workbook

axiom expectedCheckpoint (h : HasType [] (.app (.lam .bit (.var 0)) (.lit true)) .bit) : HasType [] (.lit true) .bit

run_cmd checkCheckpoint `Workbook.betaBit `expectedCheckpoint
