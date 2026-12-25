namespace ScienceLib.Budget

inductive Verdict where
  | compatible
  | missingSupply (minimum : Nat)
  | missingSink (minimum : Nat)
  deriving BEq, DecidableEq, Repr

/-- A known hard cap on aggregate balance error, not a standard deviation. -/
def assess (initial incoming outgoing finalStock cap : Nat) : Verdict :=
  let left := initial + incoming
  let right := finalStock + outgoing
  if right > left + cap then .missingSupply (right - (left + cap))
  else if left > right + cap then .missingSink (left - (right + cap))
  else .compatible

/-- True if a pair of nonnegative unrecorded flows closes the balance to tolerance. -/
def fits (a i o b cap supply sink : Nat) : Prop :=
  a+i+supply ≤ b+o+sink+cap ∧ b+o+sink ≤ a+i+supply+cap

theorem compatibleIff (a i o b cap : Nat) :
    assess a i o b cap = .compatible ↔ fits a i o b cap 0 0 := by
  unfold assess fits
  dsimp
  split <;> try split
  all_goals simp_all <;> omega

theorem supplyNecessary (a i o b cap n s k : Nat)
    (verdict : assess a i o b cap = .missingSupply n) (h : fits a i o b cap s k) :
    n ≤ s := by
  unfold fits at h
  simp [assess] at verdict
  split at verdict <;> try split at verdict
  all_goals cases verdict <;> omega

theorem sinkNecessary (a i o b cap n s k : Nat)
    (verdict : assess a i o b cap = .missingSink n) (h : fits a i o b cap s k) :
    n ≤ k := by
  unfold fits at h
  simp [assess] at verdict
  split at verdict <;> try split at verdict
  all_goals cases verdict <;> omega

theorem noFreeOutput (stock work waste : Nat)
    (h : stock = stock + work + waste) : work = 0 := by omega

end ScienceLib.Budget
