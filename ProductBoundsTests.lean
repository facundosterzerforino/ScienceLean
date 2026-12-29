import Symbolic
open ScienceLean.Language
open Lean (Rat)

-- Reference fixtures for two independently varying inputs, not x*x.
-- Exercise the scalar evaluator at every corner. Both endpoints must be
-- attained; an unnecessarily wide enclosure cannot pass this oracle.
private def corners (a b c d lo hi : Rat) : Bool := Id.run do
  let .ok mass := quantity "1" "kg" | return false
  let .ok accel := quantity "1" "m/s²" | return false
  let mut values := []
  for x in [a,b] do
    for y in [c,d] do
      let .ok f := combineQ "*" {mass with n := x} {accel with n := y} | return false
      if f.u != "N" || f.n < lo || f.n > hi then return false
      values := f.n :: values
  let actual := Symbolic.Band.product ⟨a,b⟩ ⟨c,d⟩
  return actual.lo == lo && actual.hi == hi && values.contains lo && values.contains hi

#guard corners 2 4 3 5 6 20
#guard corners 2 4 (-5) (-3) (-20) (-6)
#guard corners (-4) (-2) (-5) (-3) 6 20
#guard corners (-4) 2 (-3) 5 (-20) 12
#guard corners (-2) 4 (-5) 3 (-20) 12
#guard corners 0 0 (-3) 7 0 0
#guard corners (1/2) (3/2) (-1/4) (1/2) (-3/8) (3/4)
#guard !(corners (-4) 2 (-3) 5 10 12)
#guard !(corners 2 4 3 5 5 21)
