import Language
open ScienceLean.Language

def fall := "science Fall where\ndiscover distance m from time s error 0 m budget 0\nfit 1 s 5 m\nfit 2 s 20 m"
#guard (run fall).toOption == some ["fit: 1 of 6 powers", "candidate: distance = k * time^2; k = [5,5] m/s²", "holdout: untested"]

def poolCase := "science Fall where\ndiscover distance m from time s error 0.5 m budget 2\nfit 1 s 5 m\npool 0.5 s 1.25 m\npool 1.5 s 11.25 m\npool 0.25 s 0.3125 m\n"
def steps := ["fit: 6 of 6 powers", "probe time = 1/4 s: separated pairs = 13; read 5/16 m; 2 remain", "probe time = 3/2 s: separated pairs = 1; read 45/4 m; 1 remain", "candidate: distance = k * time^2; k = [43/9,47/9] m/s²"]
#guard (run poolCase).toOption == some (steps ++ ["holdout: untested"])

-- Holdout is never used for tuning or choosing an experiment.
def reserved := poolCase ++ "holdout 3 s 45 m"
#guard (run reserved).toOption == some (steps ++ ["holdout: compatible (1 of 1); no refit"])
#guard (run (reserved.replace "45 m" "99 m")).toOption == some (steps ++ ["holdout: conflict (0 of 1); no refit"])
#guard (run (reserved.replace "s 1.25 m" "s -900 m")).toOption == (run reserved).toOption

-- Known coefficient units are an optional prior, not a discovery.
#guard (run (fall ++ "\ncoefficient m/s²")).toOption == (run fall).toOption
#guard (run (fall ++ "\ncoefficient m/s")).toOption == some
  ["fit: 0 of 6 powers", "no compatible power", "holdout: untested"]
#guard (run (fall ++ "\ncoefficient m/s\ncoefficient m/s²")).toOption.isNone

def quoted := "science Draft where\ndiscover d m from t s error 0 m budget 0 | example\nfit 1 s 1 m | example"
#guard (review "example" quoted).toOption.isNone

def reports (src line : String) : Bool :=
  (run src).toOption.any (fun ls => ls.contains line)
#guard reports (poolCase.replace "budget 2" "budget 1") "ambiguous: budget reached"
#guard reports (poolCase.replace "0.3125 m" "400 m") "no compatible power"
#guard reports (poolCase.replace "0.5 m budget" "5 m budget") "ambiguous: no separated pairs"
#guard reports (fall.replace "fit 2 s 20 m" "") "ambiguous: pool exhausted"
#guard reports (fall.replace "20 m" "1.25 m") "candidate: distance = k * time^-2; k = [5,5] m^1·s^2"
#guard reports (fall.replace "20 m" "-1 m") "no compatible power"
#guard (run (fall ++ "\nholdout 2.0 s 20 m")).toOption.isNone
#guard (run (reserved ++ "\nholdout 4 s 80 m")).toOption.isNone
#guard (run (fall.replace "2 s" "0 s")).toOption.isNone
#guard (run (fall.replace "2 s" "2 m")).toOption.isNone
#guard (run (fall.replace "budget 0" "budget 65")).toOption.isNone
#guard (run (fall.replace "error 0" "error -1")).toOption.isNone
#guard (run (fall.replace "error 0 m" "error 0 s")).toOption.isNone
#guard (run (fall.replace "fit" "pool")).toOption.isNone

-- Touching closed intervals cannot guarantee discrimination.
open ScienceLean.Discovery
#guard (choose [⟨0,1,1⟩,⟨1,1,1⟩] 1 [3]).isNone
#guard choose [⟨0,1,1⟩,⟨1,1,1⟩] 1 [3,4] == some (4,1)
