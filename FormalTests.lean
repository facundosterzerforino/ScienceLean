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
-- Trailing zeros preserve magnitude but narrow the printed precision.
open ScienceLib.PaperStats.Printed
#guard (parseDecimal "0.05").map (fun r => (r.ticks, r.radius)) == some (50000,5000)
#guard (parseDecimal "0.050").map (fun r => (r.ticks, r.radius)) == some (50000,500)
#guard (parseDecimal "001.000001").map (fun r => (r.ticks, r.radius)) == some (1000001,1)
#guard (parseDecimal "9").map (fun r => (r.ticks, r.radius)) == some (9000000,500000)
#guard (parseProbability "1.000001").isNone
#guard (parseProbability "1.000000").isSome
#guard (parseProbability "0.000001").map (·.ticks) == some 1
#guard ["", "0000000000000", "1.", ".1", "-0", "1.0000001", "1.1.1", "0.０", "1e0"].all
  (fun s => (parseDecimal s).isNone)
#print axioms digitsSound
#print axioms parseDecimalSound
#print axioms parseProbabilitySound
-- One success iff well-formed; decisions apply to the true rounding band,
-- including sub-millionth values not representable by the parser itself.
#print axioms decimalAccepted
#print axioms probabilityAccepted
#print axioms printedCovers
#print axioms printedWaldSound
#guard (parseDecimal "000000000001.009090").map (fun r => (r.ticks,r.radius)) == some (1009090,1)
#guard (parseDecimal "0.100000").map (·.radius) == some 1
