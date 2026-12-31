import Quantile
import PaperStats
open ScienceLib.ChiSquare

#guard quantile 2 50000 == some (5991464,5991465)
#guard quantile 1 50000 == some (3841458,3841459)
#guard quantile 2 10000 == some (9210340,9210341)
#guard (quantile 10 1).isNone
#guard (quantile 0 50000).isNone
#guard (quantile 11 50000).isNone
#guard (quantile 2 0).isNone
#guard (quantile 2 scale).isNone
#guard !(checkCritical 2 50000 5991465 5991466)
#guard !(checkCritical 2 50000 5991463 5991464)
#guard !(checkCritical 2 50000 5991465 5991464)
#guard !(checkCritical 2 50000 0 40000001)
def matchesTable : Bool := (List.range 10).all fun i =>
  let d := i+1
  match quantile d 50000, ScienceLib.PaperStats.critical95 d with
  | some (l,u), some v => u == l+1 && 1000*v ≤ l+500 && u ≤ 1000*v+500
  | _, _ => false
#guard matchesTable
#print axioms quantileSound
#print axioms quantileDomain
