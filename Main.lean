import Language
open ScienceLean.Language

def main (args : List String) : IO Unit := do
  if args == ["--version"] then return ← IO.println "ScienceLean 1.0.0"
  if args == ["--help"] then return ← IO.println "Usage: sh science.sh MODEL.sci | audit [--exact|--series] PAPER.sci (shell) | review SOURCE DRAFT | freeze TRAIN | predict FROZEN INPUTS | judge FROZEN INPUTS PREDICTIONS KEY | score MODEL | plan MODEL | prove [--series] MODEL | remember SOURCE | reuse MEMORY MODEL | network FILE ..."
  let result ← match args with
    | ["freeze",file] => pure ((Blind.freeze (← IO.FS.readFile file)).map (fun s => [s]))
    | ["predict",archive,queries] =>
      pure ((Blind.predict (← IO.FS.readFile archive) (← IO.FS.readFile queries)).map (fun s => [s]))
    | ["judge",archive,queries,printed,key] => do
      let prepared := Blind.prepare (← IO.FS.readFile archive) (← IO.FS.readFile queries)
        (← IO.FS.readFile printed)
      match prepared with
      | .error e => pure (.error e)
      | .ok score => pure (score (← IO.FS.readFile key))
    | ["score",file] => pure (scoreStudy (← IO.FS.readFile file))
    | ["plan",file] => pure (planExperiments (← IO.FS.readFile file))
    | "network" :: files => pure (knowledge (← files.mapM (fun (path : String) => IO.FS.readFile (System.FilePath.mk path))))
    | ["series-report",file] => pure (seriesPaper (← IO.FS.readFile file) false)
    | ["series-proof",file] => pure (seriesPaper (← IO.FS.readFile file) true)
    | ["exact-report",file] => pure (exactPaper (← IO.FS.readFile file))
    | [file] => pure (run (← IO.FS.readFile file))
    | ["prove",file] => pure (Certificate.emit (← IO.FS.readFile file))
    | ["remember",file] => pure ((remember (← IO.FS.readFile file)).map (fun s => [s]))
    | ["reuse",mem,file] => pure (reuse (← IO.FS.readFile mem) (← IO.FS.readFile file))
    | ["review",source,draft] => pure (review (← IO.FS.readFile source) (← IO.FS.readFile draft))
    | _ => throw (IO.userError "invalid arguments; see --help")
  match result with
  | .ok lines => lines.forM IO.println
  | .error e => throw (IO.userError e)
