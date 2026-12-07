theorem signedReceipt (s : Seal) (sig : Signed) (stamp : Barcode → Signed) : Signed := by
  exact sig
