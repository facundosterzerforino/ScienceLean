import Language
open ScienceLean.Language

def tiedPlan := "science Tie where\nsymbolic distance m error 0.5 m ops 0\nvar left m\nvar right m\nfit 1 1 -> 1\nfit 2 2 -> 2\ntry 3 4\ntry 4 7\ntry 3 5\n"
def bestPlan := ["best: left = 4 m, right = 7 m; separated 1/1 pairs; minimum positive gap 2 m", "left: [7/2,9/2] m", "right: [13/2,15/2] m"]
#guard (planExperiments tiedPlan).toOption == some bestPlan

#guard (planExperiments (tiedPlan.replace "try 4 7\ntry 3 5" "try 3 5\ntry 4 7")).toOption == some bestPlan
#guard (planExperiments (tiedPlan ++ "try 5 8")).toOption == some bestPlan
#guard (planExperiments (tiedPlan.replace "try 4 7\ntry 3 5" "try 5 5")).toOption == some ["ambiguous: no disjoint reading bands"]
#guard (planExperiments (tiedPlan ++ "try 1 1.0")).toOption.isNone
#guard (planExperiments (tiedPlan ++ "try 3.0 4")).toOption.isNone
#guard (planExperiments (tiedPlan ++ "try 5 0 -> 8")).toOption.isNone
#guard (planExperiments (tiedPlan ++ "holdout 5 0 -> 8")).toOption.isNone
#guard (planExperiments (tiedPlan.replace "fit 2 2" "fit 2 7")).toOption == some ["only one minimum-cost candidate"]
#guard (planExperiments (tiedPlan.replace "distance m error 0.5 m" "distance s error 0.5 s")).toOption == some ["no compatible expression"]

def ratios := "science Ratios where\nsymbolic speed m/s error 0 m/s ops 1\nvar d m\nvar t s\nvar u s\nfit 6 2 2 -> 3\nfit 8 4 4 -> 2\ntry 9 0 3"
#guard (planExperiments ratios).toOption == some ["undefined: no common setting"]
#guard (planExperiments (ratios ++ "\ntry 12 3 4")).toOption == some ["best: d = 12 m, t = 3 s, u = 4 s; separated 1/1 pairs; minimum positive gap 1 m/s", "(d / t): [4,4] m/s", "(d / u): [3,3] m/s", "skipped undefined settings: 1"]

def triple := "science Triple where\nsymbolic y m error 0 m ops 0\nvar a m\nvar b m\nvar c m\nfit 1 1 1 -> 1\nfit 2 2 2 -> 2\ntry 0 0 100\ntry 4 5 6"
#guard (planExperiments triple).toOption.any (fun ls => ls.head? == some "best: a = 4 m, b = 5 m, c = 6 m; separated 3/3 pairs; minimum positive gap 1 m")
