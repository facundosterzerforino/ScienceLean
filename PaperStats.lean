import Lean

namespace ScienceLib.PaperStats

-- Fixed decimal ticks. Preserve the author's inclusive threshold.
def scale : Nat := 1000000

def count (alpha : Nat) (ps : List Nat) : Nat :=
  (ps.filter fun p => decide (p ≤ alpha)).length

def majority (k n : Nat) := decide (2*k > n)

def includesOne (low high : Nat) := decide (low ≤ scale ∧ scale ≤ high)

theorem notMajority {n k : Nat} (h : 2*k ≤ n) : ¬ (2*k > n) := by omega

-- NIST/SEMATECH 1.3.6.7.4, upper-tail 0.05, df 1..10, milliticks.
-- External reference data, not a theorem about the chi-square distribution.
def critical95 (df : Nat) : Option Nat :=
  [3841,5991,7815,9488,11070,12592,14067,15507,16919,18307].get? (df-1) |>.filter (fun _ => df != 0)

-- Return none if the rounded statistic and tabulated critical bands touch.
def above (w half cut : Nat) : Option Bool :=
  if w > 1000*cut + 500 + half then some true
  else if w + half + 500 < 1000*cut then some false else none

theorem belowSound {w half cut : Nat} (h : above w half cut = some false) :
    w + half + 500 < 1000*cut := by
  unfold above at h
  split at h
  · contradiction
  · split at h <;> first | assumption | contradiction

-- Numerical diagnostic only. Positive lower-gamma series (DLMF 8.7.3).
-- For z <= 20, truncate after 128 updates; never used by the proof path.
def tailApprox (w df : Nat) : Option Nat := Id.run do
  if w > 40 * scale || df == 0 || df > 10 then return none
  let z := w.toUInt64.toFloat / 2000000.0
  let mut twice := if df % 2 == 0 then 0 else 1
  let mut term := (-z).exp
  if twice == 1 then term := term * 2.0 * (z / 3.141592653589793).sqrt
  for _ in [:(df-twice)/2] do
    twice := twice + 2
    term := term * (2.0*z) / twice.toUInt64.toFloat
  let mut accum := term
  for _ in [:128] do
    twice := twice + 2
    term := term * (2.0*z) / twice.toUInt64.toFloat
    accum := accum + term
  let q := max 0.0 (min 1.0 (1.0-accum))
  return some ((q*1000.0+0.5).toUInt64.toNat)

end ScienceLib.PaperStats
