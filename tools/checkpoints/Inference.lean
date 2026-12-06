open Workbook

axiom expectedCheckpoint : infer [] (.gate (.lit false) (.lam .bit (.var 0)) (.lit true)) = none

run_cmd checkCheckpoint `Workbook.mixedBranches `expectedCheckpoint
