import ChiSquare

namespace ScienceLib.ChiSquare

-- Alpha is an upper-tail probability in millionths, not a CDF percentile.
-- Compare before rounding the probability. Strict bounds let the real
-- proof use a fixed positive margin even when alpha is a grid point.
def leftOfCritical (d a w : Nat) : Bool :=
  let b := box w w d
  !(cross (mul (cut a) b.dl) b.nu)

def rightOfCritical (d a w : Nat) : Bool :=
  let b := box w w d
  !(cross b.nl (mul (cut a) b.du))

def checkCritical (d a l u : Nat) : Bool :=
  1 ≤ d && d ≤ 10 && 0 < a && a < scale && l < u && u ≤ 40000000 &&
    leftOfCritical d a l && rightOfCritical d a u

-- Refining a bracket never drops an endpoint without a strict witness.
-- Stop on an ambiguous midpoint rather than deciding by the center.
private def refineCut (d a : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, l, u => (l,u)
  | n+1, l, u =>
    if u ≤ l+1 then (l,u) else
      let m := (l+u)/2
      if leftOfCritical d a m then refineCut d a n m u
      else if rightOfCritical d a m then refineCut d a n l m
      else (l,u)

private theorem preserve {d a : Nat} (n l u : Nat) (ok : checkCritical d a l u = true) :
    let c := refineCut d a n l u
    checkCritical d a c.1 c.2 = true := by
  induction n generalizing l u with
  | zero => exact ok
  | succ n ih =>
    rw [refineCut]
    split
    · exact ok
    · dsimp only
      have parts := ok
      simp only [checkCritical,Bool.and_eq_true,decide_eq_true_eq] at parts
      obtain ⟨⟨⟨⟨params,_⟩,cap⟩,left⟩,right⟩ := parts
      split
      · rename_i good
        apply ih
        simp only [checkCritical,Bool.and_eq_true,decide_eq_true_eq]
        exact ⟨⟨⟨⟨params,by omega⟩,cap⟩,good⟩,right⟩
      · split
        · rename_i good
          apply ih
          simp only [checkCritical,Bool.and_eq_true,decide_eq_true_eq]
          exact ⟨⟨⟨⟨params,by omega⟩,by omega⟩,left⟩,good⟩
        · exact ok

/-- Invert the upper tail on [0,40]; output statistic ticks of 10^-6.
    No extrapolation if the endpoint checks cannot bracket the target. -/
def quantile (d a : Nat) : Option (Nat × Nat) :=
  if checkCritical d a 0 40000000 then some (refineCut d a 26 0 40000000) else none

theorem quantileSound {d a l u : Nat} (out : quantile d a = some (l,u)) :
    checkCritical d a l u = true := by
  unfold quantile at out
  split at out
  · rename_i ok
    have valid := preserve 26 0 40000000 ok
    rw [Option.some.inj out] at valid
    exact valid
  · cases out

theorem quantileDomain (d a : Nat) : (∃ l u, quantile d a = some (l,u)) ↔
    1 ≤ d ∧ d ≤ 10 ∧ 0 < a ∧ a < scale ∧ leftOfCritical d a 0 = true ∧
      rightOfCritical d a 40000000 = true := by
  have h : (∃ l u, quantile d a = some (l,u)) ↔ checkCritical d a 0 40000000 = true := by
    unfold quantile
    split
    · rename_i ok
      generalize refineCut d a 26 0 40000000 = z
      rcases z with ⟨l,u⟩
      exact ⟨fun _ => ok, fun _ => ⟨l,u,rfl⟩⟩
    · rename_i bad
      constructor
      · rintro ⟨_,_,e⟩; cases e
      · intro hbad; exact False.elim (bad hbad)
  rw [h]
  simp only [checkCritical,Bool.and_eq_true,decide_eq_true_eq, and_assoc]
  simp

end ScienceLib.ChiSquare
