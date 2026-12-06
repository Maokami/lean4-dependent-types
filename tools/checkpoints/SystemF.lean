open Poly

axiom expectedCheckpoint : Has 0 [] (.tapp polyId (.arr .bit .bit)) (.arr (.arr .bit .bit) (.arr .bit .bit))

run_cmd checkCheckpoint `Poly.arrowSpecialization `expectedCheckpoint
