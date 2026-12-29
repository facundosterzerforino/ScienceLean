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
#guard (knowledge [forceData,"enclose Force -4 2 -3 5"]).toOption.any
  (fun lines => lines.contains "Force: enclosure [-20,12] N")
#guard (knowledge [speedData,"enclose Speed 2 4 -4 -2"]).toOption.any
  (fun ls => ls.contains "Speed: enclosure [-2,-1/2] m/s")
#guard networkError [speedData,"enclose Speed 2 4 -1 1"] == "divisor interval contains zero"
#guard networkError [speedData,"enclose Speed 1 2 0 1"] == "divisor interval contains zero"
-- Columns are distance, acceleration, mass, time. The engine must remap by name.
#guard (knowledge [workData,powerData,forceData,speedData,"enclose Work 10 12 2 3 2 4 2 2"]).toOption.any
  (fun ls => ls.contains "Work: enclosure [40,144] J")
#guard networkError [powerData,forceData,speedData,"enclose Power 10 12 2 3 2 4 -1 1"] == "divisor interval contains zero"
def bandQuery := "enclose Work 10 12 2 3 2 4 2 2 with Force 1 N Speed 0.5 m/s"
#guard (knowledge (batch ++ [bandQuery])).toOption == some (expectedNet ++ ["Work: enclosure [27,169] J"])
#guard networkError (batch ++ [bandQuery.replace "1 N" "1 J"]) == "invalid uncertainty: Force"
def lengthModel := "science Length where\nsymbolic side m error 0 m ops 1\nvar speed m/s\nvar time s\nfit 2 3 -> 6\nfit 4 2 -> 8\nholdout 1 2 -> 2"
def squareModel := "science Square where\nsymbolic area m² error 0 m² ops 1\nassume Length\nvar time s\nvar speed m/s\nfit 4 2 -> 64\nfit 3 2 -> 36\nholdout 1 5 -> 25"
#guard (knowledge [squareModel,lengthModel,"enclose Square 1 1 -2 3 with Length 1 m"]).toOption.any
  (fun ls => ls.contains "Square: enclosure [0,16] m²")
def sumStudy := "science Sum where\nsymbolic y m error 0 m ops 1\nvar a m\nvar b m\nfit 1 2 -> 3\nfit 3 1 -> 4\nholdout 4 1 -> 5"
#guard (knowledge [sumStudy,"enclose Sum -1 2 1 4"]).toOption.any (fun ls => ls.contains "Sum: enclosure [0,6] m")
#guard (knowledge [sumStudy.replace "1 2 -> 3" "1 2 -> -1" |>.replace "3 1 -> 4" "3 1 -> 2" |>.replace "4 1 -> 5" "4 1 -> 3","enclose Sum -1 2 1 4"]).toOption.any (fun ls => ls.contains "Sum: enclosure [-5,1] m")
#guard networkError (batch ++ [bandQuery ++ " Force 2 N"]) == "invalid uncertainty: Force"
#guard networkError (batch ++ [bandQuery.replace "1 N" "-1 N"]) == "invalid uncertainty: Force"
#guard networkError [forceData,"enclose Force 3 2 1 4"] == "reversed enclosure: mass"
#guard networkError [forceData,"enclose Force 3 4"] == "missing endpoints"
#guard networkError [unusedStudy,forceData,"enclose Raw 1 2 3 4 with Force 1 N"] == "invalid uncertainty: Force"
#guard (knowledge [forceData,"enclose Force 3 3 2 2"]).toOption.any (fun ls => ls.contains "Force: enclosure [6,6] N")
#guard (knowledge [squareModel,lengthModel,"enclose Square 1 1 -2 3"]).toOption.any (fun ls => ls.contains "Square: enclosure [0,9] m²")
