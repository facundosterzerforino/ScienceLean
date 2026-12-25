import ScienceLib
open ScienceLib

-- A head start cannot keep the slower runner ahead forever.
example (fast slow gap : Nat) (h : slow < fast) :
    ¬ (∀ t : Nat, fast*t ≤ gap + slow*t) := by
  obtain ⟨t, pass⟩ := overtakes fast slow gap h
  exact fun never => Nat.not_le_of_gt pass (never t)

example : 10 * 10 = 90 + 1 * 10 := by decide
example : 10 * 11 > 90 + 1 * 11 := by decide
#print axioms ScienceLib.overtakes

-- A strict mass ordering of speeds contradicts ideal free fall.
example (heavy light g a b t : Nat) (hl : 0 < light) (lt : light < heavy)
    (first : heavy*a = heavy*g) (second : light*b = light*g) :
    ¬ (a*t > b*t) := by
  rw [freeFall heavy a g (Nat.lt_trans hl lt) first, freeFall light b g hl second]
  exact Nat.lt_irrefl _

-- Without a positive mass the equation does not determine acceleration.
example : 0 * 3 = 0 * 5 ∧ (3 : Nat) ≠ 5 := by decide
#print axioms ScienceLib.freeFall
