import Language
open ScienceLean.Language

def train := "science Speed where\nsymbolic speed m/s error 0 m/s ops 1\nvar distance m\nvar time s\nfit 10 2 -> 5\nfit 12 4 -> 3"
def frozen := "blind-v1 Speed speed m/s := (distance / time)" ++ "\n" ++ train
def inputs := "inputs distance m time s\nA 9 3\nB 7 2\nC 4 0"
def answers := "target speed m/s\nC 0\nB 4\nA 3"
def predictions := "A 9 3 -> 3\nB 7 2 -> 7/2\nC 4 0 -> undefined"
#guard (Blind.freeze train).toOption == some frozen

#guard (Blind.freeze (train ++ "\nholdout 9 3 -> 3")).toOption.isNone
#guard (Blind.predict frozen inputs).toOption == some predictions
#guard (Blind.predict (frozen.replace " / " " * ") inputs).toOption.isNone
#guard (Blind.predict frozen (inputs.replace "9 3" "10.0 2")).toOption.isNone
#guard (Blind.predict frozen (inputs.replace "4 0" "9 3.0")).toOption.isNone
#guard (Blind.predict frozen (inputs.replace "B 7" "A 7")).toOption.isNone
#guard (Blind.predict frozen (inputs.replace "B 7" "B 7 4")).toOption.isNone
#guard (Blind.predict frozen (inputs.replace "time s" "time m")).toOption.isNone

def judge (printed key : String) := do
  let score ← Blind.prepare frozen inputs printed
  score key
#guard (judge predictions answers).toOption == some ["A: compatible", "B: conflict", "C: undefined", "total 3; compatible 1; conflicts 1; undefined 1; no refit"]
#guard (judge predictions (answers.replace "B 4" "B 3.5")).toOption.any
  (fun ls => ls.contains "total 3; compatible 2; conflicts 0; undefined 1; no refit")
#guard (judge (predictions.replace "7/2" "4") answers).toOption.isNone
#guard (judge predictions (answers.replace "B 4" "C 4")).toOption.isNone
#guard (judge predictions (answers.replace "B 4" "D 4")).toOption.isNone
#guard (judge predictions (answers.replace "B 4" "")).toOption.isNone
#guard (judge predictions (answers.replace "m/s" "m")).toOption.isNone
