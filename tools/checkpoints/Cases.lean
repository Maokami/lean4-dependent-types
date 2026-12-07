variable {Seal Barcode Signed : Prop}

axiom expectedCheckpoint (s : Seal) (sig : Signed) (stamp : Barcode → Signed) : Signed

run_cmd checkCheckpoint `signedReceipt `expectedCheckpoint
