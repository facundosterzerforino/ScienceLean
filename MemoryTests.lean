import Language
open ScienceLean.Language

def triangleSource := "science Triangle where\nsymbolic area m² error 0 m² ops 2\nvar base m\nvar height m\nfit 3 4 -> 6\nfit 5 6 -> 15\nfit 0 8 -> 0\nholdout 7 3 -> 10.5"
def archived := "memory-v1 Triangle area m² := 1/2 * (base * height)" ++ "\n" ++ triangleSource
#guard (remember triangleSource).toOption == some archived
#guard (remember (triangleSource.replace "10.5" "11")).toOption.isNone
#guard (remember (triangleSource.replace "holdout 7 3 -> 10.5" "")).toOption.isNone

def prism := "science Prism where\nsymbolic volume m³ error 0 m³ ops 1\nassume Triangle\nvar length m\nvar height m\nvar base m\nfit 2 3 4 -> 12\nfit 3 2 5 -> 15\nfit 4 5 2 -> 20\nholdout 8 3 5 -> 60"
def expectedPrism := ["assumed Triangle: @area = 1/2 * (base * height) m²; 3 fit, 1 holdout; error 0 m²", "minimum cost 1; 1 candidate(s)", "volume = (@area * length)", "holdout: predicted 60 m³; compatible"]
#guard (reuse archived prism).toOption == some expectedPrism
#guard (run (prism.replace "assume Triangle" "")).toOption == some ["no compatible expression"]

-- The archive stores evidence, not executable formulas. Replay must succeed first.
#guard (reuse (archived.replace "1/2 *" "2 *") prism).toOption.isNone
#guard (reuse (archived.replace "10.5" "11") prism).toOption.isNone
#guard (reuse (archived.replace "3 4 -> 6" "3 4 -> 7") prism).toOption.isNone
#guard (reuse archived (prism.replace "assume Triangle" "")).toOption.isNone
#guard (reuse archived (prism.replace "assume Triangle" "assume Other")).toOption.isNone
#guard (reuse archived (prism.replace "var height m" "var height s")).toOption.isNone
#guard (reuse archived (prism.replace "var base m" "var width m")).toOption.isNone
#guard (reuse archived (prism.replace "var length" "var area")).toOption.isNone
#guard (reuse archived (prism.replace "volume" "area")).toOption.isNone
#guard (reuse archived (prism.replace "-> 60" "-> 61")).toOption == some
  (expectedPrism.take 3 ++ ["holdout: predicted 60 m³; conflict"])

def ambiguousSource := "science Tie where\nsymbolic y m error 0 m ops 0\nvar a m\nvar b m\nfit 1 1 -> 1\nfit 2 2 -> 2\nholdout 3 4 -> 4"
#guard (remember ambiguousSource).toOption.isNone

def speedSource := "science Speed where\nsymbolic speed m/s error 0 m/s ops 1\nvar distance m\nvar time s\nfit 10 2 -> 5\nfit 12 4 -> 3\nholdout 7 1 -> 7"
def travel := "science Travel where\nsymbolic path m error 0 m ops 1\nassume Speed\nvar time s\nvar duration s\nvar distance m\nfit 2 4 10 -> 20\nfit 4 6 12 -> 18\nholdout 3 8 9 -> 24"
def replaySpeed (model : String) := (remember speedSource).toOption.bind fun m => (reuse m model).toOption
#guard (replaySpeed travel).any (fun lines => lines.contains "path = (@speed * duration)" && lines.contains "holdout: predicted 24 m; compatible")
#guard (replaySpeed (travel.replace "3 8 9" "0 8 9")).any (fun lines => lines.contains "holdout: undefined")
