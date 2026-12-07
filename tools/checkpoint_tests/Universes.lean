theorem apartOneTwo : ¬ Join Path (.univ 1) (.univ 2) := by
  intro h; have eq := apart h; contradiction
