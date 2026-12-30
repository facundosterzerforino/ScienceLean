import Language
open ScienceLean.Language

def fifth := "science FifthPower where\nsymbolic y 1 error 0 1 ops 4 limit 50000\nvar x 1\nfit 1 -> 2\nfit 2 -> 64\nfit 3 -> 486\nholdout 4 -> 2048"
def fifthAnswer := ["minimum cost 5; 1 candidate(s)", "y = 2 * (x * (x * (x * (x * x))))", "holdout: predicted 2048 1; compatible"]
#guard (run fifth).toOption.any (fun ls => ls.drop 1 == fifthAnswer)

def stopped (r : Except String (List String)) (n : Nat) : Bool :=
  match r with
  | .error msg => msg == s!"search truncated at {n} attempts; minimum not certified"
  | _ => false

-- All previous layers fit in 293 attempts; the fourth is essential.
#guard stopped (run (fifth.replace "50000" "293")) 293
#guard stopped (run (fifth.replace "50000" "2564")) 2564
#guard (run (fifth.replace "50000" "2565")).toOption ==
  some ("search: 2565/2565 attempts; ops <= 4" :: fifthAnswer)
#guard (run (fifth.replace "ops 4" "ops 3")).toOption ==
  some ["search: 293/50000 attempts; ops <= 3", "no compatible expression"]
#guard (run (fifth.replace "50000" "0")).toOption.isNone
#guard (run (fifth.replace "50000" "50001")).toOption.isNone
#guard (run (fifth.replace "ops 4" "ops 5")).toOption.isNone
#guard (run (fifth.replace "ops 4" "ops 2")).toOption.isNone
#guard (run (fifth.replace "limit 50000" "")).toOption.isNone
#guard stopped (Certificate.emit (fifth.replace "50000" "1")) 1

def scaled := "science Scale where\nsymbolic y m error 0 m ops 3 limit 5\nvar x m\nfit 1 -> 2\nfit 2 -> 4\nholdout 3 -> 6"

-- A scaled leaf can tie a binary expression. Never accept it prematurely.
#guard stopped (run (scaled.replace "limit 5" "limit 1")) 1
#guard (remember (scaled.replace "limit 5" "limit 1")).toOption.isNone
#guard (run scaled).toOption == some ["search: 5/5 attempts; ops <= 3",
  "minimum cost 1; 2 candidate(s)","y = 2 * x","holdout: predicted 6 m; compatible",
  "y = (x + x)","holdout: predicted 6 m; compatible"]

-- Equal units with different names: commute and reassociate, but keep x*x*y.
def boxStudy := "science Box where\nsymbolic v m³ error 0 m³ ops 3 limit 800\nvar y m\nvar x m\nfit 1 2 -> 4\nfit 2 3 -> 18\nfit 3 5 -> 75\nholdout 4 3 -> 36"
#guard (run boxStudy).toOption.any (fun ls => ls.drop 1 ==
  ["minimum cost 2; 1 candidate(s)", "v = (x * (x * y))", "holdout: predicted 36 m³; compatible"])
#guard (run (boxStudy.replace "4 3 -> 36" "4 3 -> 35")).toOption.any
  (fun ls => ls.contains "holdout: predicted 36 m³; conflict")
#guard stopped (run (boxStudy.replace "800" "1")) 1
