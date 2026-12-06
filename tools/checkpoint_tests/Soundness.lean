theorem checkedTyping (h : checkCore d k Γ t A = .ok ()) : Has Path Γ t A := by
  obtain ⟨_, _, typing⟩ := checkSound h; exact typing
