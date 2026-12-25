import Language

-- The transport accepts one pipe-delimited model per line, never Lean code.
def main : IO Unit := do
  let source ← IO.getStdin
  let dest ← IO.getStdout
  dest.putStrLn "ready"
  dest.flush
  repeat
    let row ← source.getLine
    if row.isEmpty then break
    let result := ScienceLean.Language.run (row.trim.replace "|" "\n")
    match result with
    | .error e => dest.putStrLn ("ERROR " ++ e)
    | .ok report => dest.putStrLn (String.intercalate "|" report)
    dest.flush
