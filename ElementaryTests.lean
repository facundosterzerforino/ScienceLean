import Language
open ScienceLean.Language

def exampleBounds := "science Elementary where\nbound sqrt 2 m² -> m\nbound exp 1 1 -> 1\nbound log 0.5 1 -> 1\nbound sin -1 1 -> 1\nbound cos 1 1 -> 1"
#guard (run exampleBounds).toOption == some ["sqrt: enclosure [1414213562,1414213563] * 1e-9 m", "exp: enclosure [2718281828,2718281829] * 1e-9 1", "log: enclosure [-693147181,-693147180] * 1e-9 1", "sin: enclosure [-841470985,-841470984] * 1e-9 1", "cos: enclosure [540302305,540302306] * 1e-9 1"]
#guard (Certificate.emit exampleBounds).toOption.isNone

def boundLine (s : String) := run ("science Check where\nbound " ++ s)
#guard (boundLine "sqrt 0 m² -> m").toOption == some ["sqrt: enclosure [0,0] * 1e-9 m"]
#guard (boundLine "sqrt 1000000000000 1 -> 1").toOption == some ["sqrt: enclosure [1000000000000000,1000000000000000] * 1e-9 1"]
#guard (boundLine "sqrt 0.000000000000000001 1 -> 1").toOption == some ["sqrt: enclosure [1,1] * 1e-9 1"]
#guard (boundLine "log 1 1 -> 1").toOption == some ["log: enclosure [0,0] * 1e-9 1"]
#guard (boundLine "log 2 1 -> 1").toOption == some ["log: enclosure [693147180,693147181] * 1e-9 1"]
#guard (boundLine "exp 0 1 -> 1").toOption == some ["exp: enclosure [1000000000,1000000000] * 1e-9 1"]
#guard (boundLine "sin -0.00000000001 1 -> 1").toOption == some ["sin: enclosure [-1,0] * 1e-9 1"]
#guard ["sqrt -1 m² -> m", "sqrt 1 m -> m", "sqrt 1 m² -> s", "sqrt 1000000000001 1 -> 1",
  "exp 1 m -> 1", "exp 1 1 -> s", "log 0 1 -> 1", "log 0.49 1 -> 1", "log 2.01 1 -> 1",
  "sin -1.01 1 -> 1", "cos 1.01 1 -> 1", "exp 2 1 -> 1", "tan 1 1 -> 1", "exp NaN 1 -> 1",
  "exp 0.000000000000000000000001 1 -> 1", "exp 0 1 -> 1\nfit 1 -> 1"].all
    (fun line => (boundLine line).toOption.isNone)
#guard (run ("science Test where\n" ++ String.join (List.replicate 65 "bound sqrt 4 1 -> 1\n"))).toOption.isNone
