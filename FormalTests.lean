import Elementary
import PaperStats
open ScienceLib.PaperStats

example (a : Nat) (xs : List Nat) : count a xs + misses a xs = xs.length :=
  countPartition a xs
example (a : Nat) (xs : List Nat) : majority (count a xs) xs.length = true ↔
    misses a xs < count a xs := majoritySpec a xs
example (l h : Nat) : includesOne l h = false ↔ h < scale ∨ scale < l :=
  excludesOneSpec l h
#guard !majority (count 50 [50,51]) 2
#guard count 50 [50,49,51] == 2
#print axioms countPartition
#print axioms majoritySpec
#print axioms excludesOneSpec
#print axioms countMonotone
-- Strict gap vs touching, and the exact inclusive p boundary.
#guard waldDecision 5093000 500 5991 24000 500 50000 == some false
#guard waldDecision 5093000 500 3841 24000 500 50000 == some true
#guard waldDecision 5992000 500 5991 24000 500 50000 == none
#guard waldDecision 5992001 500 5991 24000 500 50000 == some true
#guard waldDecision 5093000 500 3841 50000 500 50000 == none
#guard waldDecision 5093000 500 3841 49500 500 50000 == some true
#guard waldDecision 5093000 500 5991 50000 0 50000 == some false
#print axioms aboveSound
#print axioms pSideSound
#print axioms waldSound
open ScienceLean.Language.Elementary
#guard (root (Lean.mkRat 1 4)).toOption == some (500000000,500000000)
#guard (root (Lean.mkRat (-1) 4)).toOption.isNone
#guard (root (Lean.mkRat 2 1)).toOption == some (1414213562,1414213563)
#print axioms rootSound
#print axioms floorSound
#print axioms ceilSound
-- A successful classification covers every row exactly once.
#guard tally [some true, none, some false, some false] == (1,2,1)
#print axioms tallyPartition
#print axioms countSpec
#print axioms halfWidthSound
#print axioms includesOneSpec
#print axioms outwardSound
