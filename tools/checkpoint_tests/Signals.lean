theorem firstTarget (h : Step probe u) : u = middle := by
  apply deterministic h; exact firstTick
