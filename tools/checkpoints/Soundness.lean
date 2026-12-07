open Core

axiom expectedCheckpoint (h : checkCore d k Γ t A = .ok ()) : Has Path Γ t A

run_cmd checkCheckpoint `Core.checkedTyping `expectedCheckpoint
