axiom expectedCheckpoint {A B C D : Prop} (f : A → B) (g : B → C) (receipt : C → D) (a : A) : D

run_cmd checkCheckpoint `dispatchReceipt `expectedCheckpoint
