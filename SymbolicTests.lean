import Language
open ScienceLean.Language

def motionData := "science Motion where\nsymbolic distance m error 0 m ops 2\nvar start m\nvar speed m/s\nvar time s\nfit 2 3 4 -> 14\nfit -1 2 5 -> 9\nfit 3 -2 1 -> 1\n"
def motionSteps := ["minimum cost 2; 1 candidate(s)", "distance = (start + (speed * time))"]
#guard (run motionData).toOption == some motionSteps

-- Same predictions, different outcomes. Never search again after seeing the holdout.
#guard (run (motionData ++ "holdout 4 5 6 -> 34")).toOption == some
  (motionSteps ++ ["holdout: predicted 34 m; compatible"])
#guard (run (motionData ++ "holdout 4 5 6 -> 33")).toOption == some
  (motionSteps ++ ["holdout: predicted 34 m; conflict"])
#guard (run (motionData ++ "holdout 2.0 3 4 -> 14")).toOption.isNone

def triangle := "science Triangle where\nsymbolic area m² error 0 m² ops 2\nvar base m\nvar height m\nfit 3 4 -> 6\nfit 5 6 -> 15\nfit 0 8 -> 0\nholdout 7 3 -> 10.5\n"
#guard (run triangle).toOption == some ["minimum cost 2; 1 candidate(s)", "area = 1/2 * (base * height)", "holdout: predicted 21/2 m²; compatible"]

-- A cheaper but dimensionally invalid match cannot win.
#guard (run (triangle.replace "area m² error 0 m²" "area kg error 0 kg")).toOption == some ["no compatible expression"]
#guard (run (triangle.replace "ops 2" "ops 0")).toOption == some ["no compatible expression"]
#guard (run (triangle.replace "ops 2" "ops 3")).toOption.isNone
#guard (run (triangle.replace "var base" "var area")).toOption.isNone
#guard (run (triangle.replace "var base" "var height")).toOption.isNone
#guard (run (triangle.replace "fit 0 8" "fit 0")).toOption.isNone
#guard (run (triangle.replace "error 0" "error -1")).toOption.isNone
#guard (run (triangle.replace "error 0 m²" "error 0 s")).toOption.isNone
#guard (run (triangle.replace "fit 0 8 -> 0" "fit 0 8 -> 1")).toOption == some ["no compatible expression"]

def algebraCase := "science A where\nsymbolic y 1 error 0 1 ops 1\nvar a 1\nvar b 1\nfit 2 6 -> 3\nfit 3 12 -> 4\nholdout 0 8 -> 0"
#guard (run algebraCase).toOption == some ["minimum cost 1; 1 candidate(s)", "y = (b / a)", "holdout: undefined"]
#guard (run (((algebraCase.replace "2 6 -> 3" "2 6 -> 4").replace "3 12 -> 4" "3 12 -> 9").replace "0 8 -> 0" "0 8 -> 8")).toOption == some
  ["minimum cost 1; 2 candidate(s)", "y = (a * a)", "holdout: predicted 0 1; conflict",
   "y = (b - a)", "holdout: predicted 8 1; compatible"]
#guard (run (algebraCase.replace "var a 1\nvar b 1" "var b 1\nvar a 1")).toOption == some
  ["minimum cost 1; 1 candidate(s)", "y = (a / b)", "holdout: undefined"]

def tied := "science Tie where\nsymbolic y m error 0 m ops 2\nvar a m\nvar b m\nfit 1 1 -> 1\nfit 2 2 -> 2\nholdout 3 4 -> 4"
#guard (run tied).toOption == some ["minimum cost 0; 2 candidate(s)", "y = a", "holdout: predicted 3 m; conflict", "y = b", "holdout: predicted 4 m; compatible"]

def signedData := "science Signed where\nsymbolic y m error 1 m ops 0\nvar x m\nfit -2 -> 6\nfit 4 -> -12\nholdout 2 -> -7"
#guard (run signedData).toOption == some ["minimum cost 1; 1 candidate(s)", "y = -3 * x", "holdout: predicted -6 m; compatible"]
#print axioms ScienceLean.Language.Symbolic.selectedFits
