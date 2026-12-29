import Language
open ScienceLean.Language

def certTied := "science Tie where\nsymbolic y m error 0 m ops 0\nvar a m\nvar b m\nfit 1 1 -> 1\nfit 2 2 -> 2\nholdout 3 4 -> 4"
#guard (Certificate.emit certTied).toOption.isNone

def certSigned := "science Signed where\nsymbolic y m error 1 m ops 0\nvar x m\nfit -2 -> 6\nfit 4 -> -12\nholdout 2 -> -7"
#guard (Certificate.emit certSigned).toOption.isSome
#guard (Certificate.emit (certSigned.replace "-7" "-8")).toOption.isNone
#guard (Certificate.emit (certSigned.replace "holdout 2 -> -7" "")).toOption.isNone
#guard (Certificate.emit (certSigned.replace "holdout 2" "holdout 4")).toOption.isNone

-- Only mutate the generated test fixture, not an input study.
def main (args : List String) : IO Unit := do
  let [mode,path] := args | throw (IO.userError "expected mutation and file")
  let source ← IO.FS.readFile path
  let altered := match mode with
    | "holdout" => source.replace "(mkRat (21) 2) (mkRat (0) 1)" "(mkRat (22) 2) (mkRat (0) 1)"
    | "scale" => source.replace "(k * (k * num" "(k * (1 * num"
    | _ => source
  if altered == source then throw (IO.userError "mutation missing")
  IO.print altered
