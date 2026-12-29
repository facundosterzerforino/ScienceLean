import Language
open ScienceLean.Language

def workData := "science Work where\nsymbolic work J error 0 J ops 1\nassume Power\nvar distance m\nvar accel m/s²\nvar mass kg\nvar time s\nfit 12 2 3 4 -> 72\nfit 15 5 1 3 -> 75\nholdout 18 3 4 6 -> 216"
def powerData := "science Power where\nsymbolic power W error 0 W ops 1\nassume Force Speed\nvar distance m\nvar accel m/s²\nvar mass kg\nvar time s\nfit 20 3 4 5 -> 48\nfit 21 5 2 3 -> 70\nholdout 16 4 3 2 -> 96"
def forceData := "science Force where\nsymbolic force N error 0 N ops 1\nvar mass kg\nvar accel m/s²\nfit 2 3 -> 6\nfit 5 4 -> 20\nholdout 3 7 -> 21"
def speedData := "science Speed where\nsymbolic speed m/s error 0 m/s ops 1\nvar distance m\nvar time s\nfit 10 2 -> 5\nfit 12 4 -> 3\nholdout 7 1 -> 7"
def expectedNet := ["Force: force = (accel * mass) N; uses [-]; supported", "Speed: speed = (distance / time) m/s; uses [-]; supported", "Power: power = (@force * @speed) W; uses [Force, Speed]; supported", "Work: work = (@power * time) J; uses [Power]; supported"]
#guard (knowledge [workData,powerData,forceData,speedData]).toOption == some expectedNet

def challenged := ["Force: force = (accel * mass) N; uses [-]; conflict", "Speed: speed = (distance / time) m/s; uses [-]; supported", "Power: power = (@force * @speed) W; uses [Force, Speed]; review: Force", "Work: work = (@power * time) J; uses [Power]; review: Power", "Force: predicted 12 N; observed 13 N; conflict"]
def batch := [workData,powerData,forceData,speedData]
#guard (knowledge (batch ++ ["challenge Force 4 3 -> 13"])).toOption == some challenged
#guard (knowledge (batch ++ ["challenge Force 4 3 -> 12"])).toOption == some
  (expectedNet ++ ["Force: predicted 12 N; observed 12 N; compatible"])

def networkError (xs : List String) : String :=
  match knowledge xs with
  | .error s => s
  | .ok _ => ""
#guard networkError [powerData,forceData] == "missing: Speed"
#guard networkError [forceData,forceData] == "duplicate node"
#guard networkError [workData,powerData.replace "Force Speed" "Work"] == "dependency cycle"
#guard networkError (batch ++ ["challenge Missing 1 -> 2"]) == "unknown challenge: Missing"
#guard networkError (batch ++ ["challenge Force 1 -> 2"]) == "wrong symbolic arity"
#guard networkError [forceData.replace "-> 21" "-> 22"] == "Force: failed holdout"
#guard networkError [powerData.replace "accel m/s²" "accel m",speedData,forceData] == "wrong memory unit: accel"
#guard (knowledge (batch ++ ["challenge Speed 9 0 -> 4"])).toOption.any (fun xs =>
  xs.contains "Speed: undefined at challenge" && xs.contains "Power: power = (@force * @speed) W; uses [Force, Speed]; review: Speed")
#guard (knowledge (batch ++ ["challenge Force 4 3 -> 13\nchallenge Force 4 3 -> 12"])).toOption.any
  (fun xs => xs.take 4 == challenged.take 4)

-- A declared but unused parent is not a scientific dependency.
def unusedStudy := "science Raw where\nsymbolic y kg error 0 kg ops 0\nassume Force\nvar accel m/s²\nvar mass kg\nfit 2 4 -> 4\nfit 3 5 -> 5\nholdout 7 6 -> 6"
#guard (knowledge [unusedStudy,forceData,"challenge Force 4 3 -> 13"]).toOption.any
  (fun xs => xs.contains "Raw: y = mass kg; uses [-]; supported")

def fromArchive := (remember forceData).toOption.bind fun archive =>
  (knowledge [workData,powerData,archive,speedData]).toOption
#guard fromArchive == some expectedNet
