import Language
open ScienceLean.Language

def main (args : List String) : IO Unit := do
  if args == ["--version"] then return ← IO.println "ScienceLean 1.0.0"
  if args == ["--help"] then return ← IO.println "Usage: sh science.sh MODEL.sci | review SOURCE DRAFT"
  let result ← match args with
    | [file] => pure (run (← IO.FS.readFile file))
    | ["review",source,draft] => pure (review (← IO.FS.readFile source) (← IO.FS.readFile draft))
    | _ => throw (IO.userError "expected MODEL or review SOURCE DRAFT")
  match result with
  | .ok lines => lines.forM IO.println
  | .error e => throw (IO.userError e)
