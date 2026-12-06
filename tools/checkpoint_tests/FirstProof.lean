theorem dispatchReceipt {A B C D : Prop} (f : A → B) (g : B → C) (receipt : C → D) (a : A) : D := by
  exact receipt (g (f a))
