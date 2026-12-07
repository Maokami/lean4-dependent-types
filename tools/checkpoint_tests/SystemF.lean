theorem arrowSpecialization : Has 0 [] (.tapp polyId (.arr .bit .bit)) (.arr (.arr .bit .bit) (.arr .bit .bit)) := by
  exact Has.tapp universal (And.intro True.intro True.intro)
