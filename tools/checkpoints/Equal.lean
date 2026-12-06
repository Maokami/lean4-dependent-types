axiom expectedCheckpoint (i j : Nat) (h : i = j) : afterLabel (afterLabel i) = afterLabel (afterLabel j)

run_cmd checkCheckpoint `sameLabelTwice `expectedCheckpoint
