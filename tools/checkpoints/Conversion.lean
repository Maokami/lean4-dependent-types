open Core

axiom expectedCheckpoint : Join Path (.app (.lam (.var 0)) (.name 0)) (.univ 0)

run_cmd checkCheckpoint `Core.betaJoin `expectedCheckpoint
