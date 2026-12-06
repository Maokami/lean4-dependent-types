theorem lookupAtZero : (lookupStamp (#v[] : Vector String 0) 0, lookupStamp #v["x"] 0) = (none, some "x") := by
  rfl
