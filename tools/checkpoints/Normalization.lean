open Workbook

axiom expectedCheckpoint : ∃ v, Steps (.lit true) v ∧ Value v

run_cmd checkCheckpoint `Workbook.literalHalts `expectedCheckpoint
