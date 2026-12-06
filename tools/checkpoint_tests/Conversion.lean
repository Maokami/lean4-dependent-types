theorem betaJoin : Join Path (.app (.lam (.var 0)) (.name 0)) (.univ 0) := by
  exact ⟨_, aliasBeta, Path.refl⟩
