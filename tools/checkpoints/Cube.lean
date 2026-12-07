open Cube

axiom expectedCheckpoint : Forms ⟨false,true,false⟩ .box .box ∧ ¬ Forms ⟨false,true,false⟩ .box .star

run_cmd checkCheckpoint `Cube.operatorOnly `expectedCheckpoint
