axiom expectedCheckpoint : (lookupStamp (#v[] : Vector String 0) 0, lookupStamp #v["x"] 0) = (none, some "x")

run_cmd checkCheckpoint `lookupAtZero `expectedCheckpoint
