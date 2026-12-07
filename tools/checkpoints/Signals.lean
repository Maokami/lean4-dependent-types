open Signals

axiom expectedCheckpoint (h : Step probe u) : u = middle

run_cmd checkCheckpoint `Signals.firstTarget `expectedCheckpoint
