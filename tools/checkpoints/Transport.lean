open Workbook

axiom expectedCheckpoint : HasType [.arr .bit .bit, .bit] (.var 1) .bit

run_cmd checkCheckpoint `Workbook.weakenBit `expectedCheckpoint
