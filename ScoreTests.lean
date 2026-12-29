import Language
open ScienceLean.Language

def splitStudy := "science Split where\nsymbolic distance m error 0 m ops 0\nvar left m\nvar right m\nfit 1 1 -> 1\nfit 2 2 -> 2\nselect 3 5 -> 3\nselect 4 6 -> 5\ntest 6 9 -> 9\ntest 8 9 -> 9\n"
def splitReport := ["selection n=2; MSE in m^2", "left: 1/2", "right: 5/2", "selected: left; fit MSE 0", "test n=2; MSE 5; MAE 2 m; test minus selection MSE 9/2", "warning: test error increased; possible overfit or shift"]
#guard (scoreStudy splitStudy).toOption == some splitReport
-- Changing only test outcomes must preserve the ranked selection and winner.
def reversedTest := (splitStudy.replace "6 9 -> 9" "6 9 -> 6").replace "8 9 -> 9" "8 9 -> 8"
#guard (scoreStudy reversedTest).toOption == some (splitReport.take 4 ++ ["test n=2; MSE 0; MAE 0 m; test minus selection MSE -1/2"])
#guard (scoreStudy (splitStudy.replace "3 5 -> 3" "3 5 -> 4")).toOption.any
  (fun xs => xs.contains "selection tie; test not scored")
#guard (scoreStudy (splitStudy.replace "6 9" "1.0 1")).toOption.isNone
#guard (scoreStudy (splitStudy.replace "8 9" "3 5.0")).toOption.isNone
#guard (scoreStudy (splitStudy.replace "test" "select")).toOption.isNone
#guard (scoreStudy (splitStudy.replace "test" "holdout")).toOption.isNone

def singularScore := "science Speed where\nsymbolic speed m/s error 0 m/s ops 1\nvar x m\nvar t s\nfit 3 1 -> 3\nfit 4 2 -> 2\nselect 1 0 -> 4\ntest 2 1 -> 2"
#guard (scoreStudy singularScore).toOption.isNone
#guard (scoreStudy (singularScore.replace "1 0 -> 4" "1 2 -> 0.5")).toOption.isSome
