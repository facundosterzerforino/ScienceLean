import Language
open ScienceLean.Language

def sampleStudy := "science Replication where\nsignificance_threshold 0.05\ntable Sample\np baseline 0.050\np followup 0.20\nclaim significant_models = 2"
#guard (run sampleStudy).toOption == some ["Sample: significant 1/2; claimed 2; conflict"]
#guard (run (sampleStudy.replace "= 2" "= 1")).toOption == some ["Sample: significant 1/2; claimed 1; consistent"]

def countsStudy := "science Bustabad2017 where\nsignificance_threshold 0.05\ntable T3_XbaI_FtM_XX\np codominante 0.0082 significant\np dominante 0.0064 significant\np recesivo 0.63\np sobredominante 0.0025 significant\np aditivo 0.093 significant or 0.72 ci 0.50 1.06\nclaim significant_models = 4\ntable T4_XbaI_MtF_XY\np codominante 0.073\np dominante 0.022 significant\np recesivo 0.41\np sobredominante 0.09\np aditivo 0.037 significant\nclaim majority"
#guard (run countsStudy).toOption == some ["T3_XbaI_FtM_XX/aditivo: marked significant; p=0.093 > 0.05; conflict", "T3_XbaI_FtM_XX/aditivo: OR 0.72; CI [0.50,1.06] includes 1", "T3_XbaI_FtM_XX: significant 3/5; claimed 4; conflict", "T4_XbaI_MtF_XY: significant 2/5; claimed majority; conflict"]
#guard (run "science Independent where\nsignificance_threshold 0.01\ntable Battery\np testA 0.01 significant\np testB 0.008\np testC 0.5\nclaim majority").toOption == some ["Battery: significant 2/3; claimed majority; consistent"]
#guard (run (sampleStudy.replace "= 2" "= 2\np extra 0.2")).toOption.isNone
#guard (run (sampleStudy.replace "followup" "baseline")).toOption.isNone
#guard (run (sampleStudy.replace "0.20" "1.001")).toOption.isNone
#guard (run (sampleStudy.replace "0.20" "-0.1")).toOption.isNone
#guard (run (sampleStudy.replace "0.20" "0.0000001")).toOption.isNone
#guard (run (countsStudy.replace "0.50 1.06" "1.06 0.50")).toOption.isNone

def waldStudy := "science Example where\nsignificance_threshold 0.05\ntable Trial\nwald test 5.093 df 2 p 0.024 significant"
#guard (run waldStudy).toOption.any (fun ls => ls.contains
  "Trial/test: Wald 5.093 df=2 p=0.024; threshold conflict; approx p=0.078; check df=1")
#guard (run (waldStudy.replace "df 2" "df 1")).toOption.any (fun ls => ls.contains
  "Trial/test: Wald 5.093 df=1 p=0.024; threshold consistent; approx p=0.024")
#guard (run (waldStudy.replace "5.093" "5.991")).toOption.any
  (fun ls => ls.any (fun l => (l.splitOn "threshold unresolved").length == 2))
#guard (run (waldStudy.replace "df 2" "df 0")).toOption.isNone
#guard (run (waldStudy.replace "0.05" "0.04")).toOption.isNone

#guard (Certificate.emit countsStudy).toOption.any (fun ls =>
  ((String.intercalate "\n" ls).splitOn "theorem audit_").length == 14)
#guard (Certificate.emit waldStudy).toOption.isSome
#guard (run waldStudy).toOption.any (fun ls => ls.contains
  "Trial: reported significant 1/1; Wald above 0, below 1, unresolved 0")
#guard (run (waldStudy ++ "\np other 0.2")).toOption.isNone
#guard (run (waldStudy.replace "df 2" "df 11")).toOption.isNone
#guard (run (waldStudy.replace "0.024" "0.050")).toOption.any (fun ls =>
  ls.any (fun l => (l.splitOn "threshold unresolved").length == 2))

#guard (run (sampleStudy.replace "= 2" "= majority")).toOption.isNone
#guard (run (sampleStudy.replace "0.20" "0.200001 significant")).toOption.any
  (fun ls => ls.contains "Sample/followup: marked significant; p=0.200001 > 0.05; conflict")
#guard (run (sampleStudy.replace "Sample" "Sample\ntable Sample")).toOption.isNone
#guard (run (sampleStudy.replace "baseline" "x;bad")).toOption.isNone
#guard (run (sampleStudy.replace "0.20" "0.20 or 1 ci 0.9 1.0")).toOption.any
  (fun ls => ls.contains "Sample/followup: OR 1; CI [0.9,1.0] includes 1")
#guard (run (waldStudy.replace "df 2" "df 10")).toOption.isSome
#guard (run (waldStudy.replace "5.093" "41.000")).toOption.any (fun ls =>
  ls.any (fun l => (l.splitOn "approximation unavailable").length == 2))

-- Same side of alpha does not validate the printed probability.
#guard (run (waldStudy.replace "0.024 significant" "0.900")).toOption.any
  (fun ls => ls.any (fun l => (l.splitOn "numeric mismatch").length == 2))
#guard (run (waldStudy.replace "0.024 significant" "0.078")).toOption.any
  (fun ls => ls.contains "Trial/test: Wald 5.093 df=2 p=0.078; threshold consistent; approx p=0.078")
#guard (run (waldStudy.replace "0.024 significant" "0.08")).toOption.any
  (fun ls => ls.all (fun l => (l.splitOn "numeric mismatch").length == 1))
#guard (run (sampleStudy.replace "0.050" "0.05")).toOption == (run sampleStudy).toOption

-- A matching printed p can still straddle alpha. Do not certify agreement.
def borderline := (waldStudy.replace "df 2" "df 1").replace "0.024" "0.050"
#guard (run borderline).toOption.any (fun ls => ls.any
  (fun l => (l.splitOn "threshold unresolved").length == 2))
#guard (Certificate.emit waldStudy).toOption.any (fun ls => ls.any
  (fun s => (s.splitOn "verdict 5093000 500 5991 24000 500 50000 = some false").length == 2))
#guard (Certificate.emit waldStudy).toOption.any (fun ls => ls.any
  (fun s => (s.splitOn "totals [(5093000,500,5991)] = (0,1,0)").length == 2))
#guard (Certificate.emit (waldStudy.replace "5.093" "5.991")).toOption.any (fun ls => ls.any
  (fun s => (s.splitOn "totals [(5991000,500,5991)] = (0,0,1)").length == 2))
#guard (exactPaper borderline).toOption.any (fun ls => ls.contains
  "Trial/test: Wald 5.093 df=1 p=0.050; threshold unresolved")
#guard (exactPaper sampleStudy).toOption == (run sampleStudy).toOption
#guard (exactPaper "science Test where\nbound sqrt 2 m² -> m").toOption.isNone
-- The same printed value can round across the cutoff at lower precision.
#guard (exactPaper ((waldStudy.replace "df 2" "df 1").replace "0.024" "0.049999")).toOption.any
  (fun ls => ls.contains "Trial/test: Wald 5.093 df=1 p=0.049999; threshold consistent")
#guard (exactPaper (waldStudy.replace "0.024" "0.0240000")).toOption.isNone
#guard (exactPaper (waldStudy.replace "5.093" "5.09e0")).toOption.isNone
-- Table-free path: center and rounding band are distinct.
#guard (seriesPaper waldStudy false).toOption.any (fun ls => ls.any (fun l =>
  (l.splitOn "point p=[0.078355,0.078356]").length == 2 &&
  (l.splitOn "threshold conflict; printed p disjoint").length == 2))
#guard (seriesPaper (waldStudy.replace "0.024" "0.078") false).toOption.any
  (fun ls => ls.any (fun l => (l.splitOn "threshold consistent; printed p overlaps").length == 2))
#guard (seriesPaper (waldStudy.replace "0.024" "0.900") false).toOption.any
  (fun ls => ls.any (fun l => (l.splitOn "threshold consistent; printed p disjoint").length == 2))
#guard (seriesPaper borderline false).toOption.any
  (fun ls => ls.any (fun l => (l.splitOn "threshold unresolved").length == 2))
#guard (seriesPaper (waldStudy.replace "5.093" "5.991") false).toOption.any
  (fun ls => ls.any (fun l => (l.splitOn "threshold unresolved").length == 2))
#guard (seriesPaper (waldStudy.replace "5.093" "41.000") false).toOption.isNone
#guard (seriesPaper (waldStudy.replace "df 2" "df 0") false).toOption.isNone
#guard (seriesPaper (waldStudy.replace "0.05" "0.01") false).toOption.isSome
#guard (seriesPaper waldStudy true).toOption.any (fun ls =>
  ls.all (fun s => (s.splitOn "cuts").length == 1 && (s.splitOn "tailApprox").length == 1) &&
  ls.any (fun s => (s.splitOn "Certified 5093000 0 2 78355 78356").length == 2))
