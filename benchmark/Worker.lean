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
    let study := row.trim.replace "|" "\n"
    let result := if study.startsWith "series:" then
        ScienceLean.Language.seriesPaper (study.drop 7) false
      else ScienceLean.Language.run study
    match result with
    | .error e => dest.putStrLn ("ERROR " ++ e)
    | .ok report => dest.putStrLn (String.intercalate "|" report)
    dest.flush
