namespace ScienceLib.Bounds
inductive Result where
  | invalid | below (gap : Int) | above (gap : Int) | overlap
  deriving BEq, DecidableEq, Repr

def classify (a b c d : Int) : Result :=
  if b < a ∨ d < c then .invalid
  else if b < c then .below (c-b)
  else if d < a then .above (a-d)
  else .overlap

/-- Every possible pair is separated by at least the reported gap. -/
theorem gapSound (a b c d x y n : Int) (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (h : classify a b c d = .below n) : 0 < n ∧ n ≤ y-x := by
  unfold classify at h
  split at h <;> try split at h
  all_goals try split at h
  all_goals cases h <;> omega

theorem overlapWitness (a b c d : Int) (h : classify a b c d = .overlap) :
    ∃ x, a ≤ x ∧ x ≤ b ∧ c ≤ x ∧ x ≤ d := by
  refine ⟨max a c, ?_⟩
  unfold classify at h
  split at h <;> try split at h
  all_goals try split at h
  all_goals cases h <;> omega


theorem reverseGapSound (a b c d x y n : Int) (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (h : classify a b c d = .above n) : 0 < n ∧ n ≤ x-y := by
  unfold classify at h
  split at h <;> try split at h
  all_goals try split at h
  all_goals cases h <;> omega

theorem sumBounds (a b c d x y : Int) (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    a+c ≤ x+y ∧ x+y ≤ b+d := by omega

theorem differenceBounds (a b c d x y : Int) (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    a-d ≤ x-y ∧ x-y ≤ b-c := by omega

end ScienceLib.Bounds
