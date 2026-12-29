import Language
open ScienceLean.Language

def certTied := "science Tie where\nsymbolic y m error 0 m ops 0\nvar a m\nvar b m\nfit 1 1 -> 1\nfit 2 2 -> 2\nholdout 3 4 -> 4"
#guard (Certificate.emit certTied).toOption.isNone

def certSigned := "science Signed where\nsymbolic y m error 1 m ops 0\nvar x m\nfit -2 -> 6\nfit 4 -> -12\nholdout 2 -> -7"
#guard (Certificate.emit certSigned).toOption.isSome
#guard (Certificate.emit (certSigned.replace "-7" "-8")).toOption.isNone
#guard (Certificate.emit (certSigned.replace "holdout 2 -> -7" "")).toOption.isNone
#guard (Certificate.emit (certSigned.replace "holdout 2" "holdout 4")).toOption.isNone
