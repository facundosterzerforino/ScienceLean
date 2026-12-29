import Language
open ScienceLean.Language

def main (args : List String) : IO Unit := do
  if args == ["--version"] then return ← IO.println "ScienceLean 1.0.0"
  if args == ["--help"] then return ← IO.println "Usage: sh science.sh MODEL.sci | review SOURCE DRAFT | score MODEL | plan MODEL | prove MODEL | remember SOURCE | reuse MEMORY MODEL | network FILE ..."
  let result ← match args with
    | ["score",file] => pure (scoreStudy (← IO.FS.readFile file))
    | ["plan",file] => pure (planExperiments (← IO.FS.readFile file))
    | "network" :: files => pure (knowledge (← files.mapM (fun (path : String) => IO.FS.readFile (System.FilePath.mk path))))
    | [file] => pure (run (← IO.FS.readFile file))
    | ["prove",file] => pure (Certificate.emit (← IO.FS.readFile file))
    | ["remember",file] => pure ((remember (← IO.FS.readFile file)).map (fun s => [s]))
    | ["reuse",mem,file] => pure (reuse (← IO.FS.readFile mem) (← IO.FS.readFile file))
    | ["review",source,draft] => pure (review (← IO.FS.readFile source) (← IO.FS.readFile draft))
    | _ => throw (IO.userError "invalid arguments; see --help")
  match result with
  | .ok lines => lines.forM IO.println
  | .error e => throw (IO.userError e)
