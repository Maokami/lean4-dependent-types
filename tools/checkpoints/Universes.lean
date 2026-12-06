open Core

axiom expectedCheckpoint : ¬ Join Path (.univ 1) (.univ 2)

run_cmd checkCheckpoint `Core.apartOneTwo `expectedCheckpoint
