open Core

axiom expectedCheckpoint : instantiate (.pi (.univ 0) (.var 1)) (.var 4) = .pi (.univ 0) (.var 5)

run_cmd checkCheckpoint `Core.nestedIndex `expectedCheckpoint
