import ChiSquare
open ScienceLib.ChiSquare

-- Published point, plus an input range; the proof must not depend on printed p.
#guard (enclose 5093000 0 2).any (fun b => 78300 ≤ b.1 && b.2 ≤ 78500 && b.2-b.1 ≤ 2)
#guard (enclose 5093000 500 2).any (fun b => 50000 < b.1 && b.2 < 80000)
#guard (enclose 5737000 500 3).any (fun b => 120000 < b.1 && b.2 < 130000)
#guard (enclose 4454000 500 1).any (fun b => b.2 < 50000)
#guard enclose 0 0 4 == some (1000000,1000000)
#guard (enclose 40000001 0 2).isNone
#guard (enclose 1000000 0 0).isNone
#guard (enclose 1000000 0 11).isNone
#guard !(verify 5093000 0 2 24000 25000)
#print axioms seriesBracket
#print axioms certifySound
#print axioms boxSound
#print axioms encloseSound
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
example : Encloses 5093000 0 2 78355 78356 := certifySound (by decide)

#print axioms tailCutSound
#print axioms positiveDen
#guard (enclose 5093000 0 2) == some (78355,78356)
#guard (enclose 5093000 500 2).any (fun b => b.1 ≤ 78355 && b.2 ≥ 78356)
#guard (enclose 0 0 1) == some (1000000,1000000)
#guard (enclose 40000000 0 10).isSome
#print axioms certified
#print axioms sideSound
#guard sideP 0 50000 50000 == some true
#guard sideP 50000 50001 50000 == none
#guard sideP 50001 50001 50000 == some false
-- All valid inputs, not just the numerical fixtures. A wider valid interval
-- must contain the chosen interval on the verifier's millionth grid.
example (w h d : Nat) : (∃ l u, enclose w h d = some (l,u)) ↔
    1 ≤ d ∧ d ≤ 10 ∧ w+h ≤ 40000000 := encloseDomain w h d
example {w h d : Nat} (hd : 1 ≤ d) (hu : d ≤ 10) (hw : w+h ≤ 40000000) :
    ∃ l u, enclose w h d = some (l,u) ∧ Certified w h d l u := encloseTotal hd hu hw
example {w h d l u a b : Nat} (out : enclose w h d = some (l,u))
    (alt : verify w h d a b = true) : a ≤ l ∧ u ≤ b := encloseTight out alt
#print axioms encloseDomain
#print axioms encloseTotal
#print axioms encloseTight
#guard (enclose 0 500000 1).any (fun p => p.2 == scale && p.1 > 0)
#guard (enclose 39999500 500 10).isSome
#guard (enclose 39999501 500 10).isNone
#guard (enclose 20000000 20000000 1).isSome
#guard verify 5093000 0 2 78354 78357
#guard !(verify 5093000 0 2 78356 78356)
#guard !(verify 5093000 0 2 78355 78355)
