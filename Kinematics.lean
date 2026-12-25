namespace ScienceLean.Kinematics
-- Natural units c=1. Exact scaled integers, not rounded measurements.
-- L is the light travel time for the same path, T the particle flight time.
theorem causal (E p m L T : Nat) (positive : 0 < E)
    (shell : E*E = p*p + m*m) (flight : E*L = p*T) : L ≤ T := by
  have bound : p ≤ E := by
    apply Classical.byContradiction
    intro h
    have lt : E < p := Nat.lt_of_not_ge h
    have a := Nat.mul_lt_mul_of_pos_left lt positive
    have b := Nat.mul_le_mul_right p (Nat.le_of_lt lt)
    exact (Nat.not_lt_of_ge (shell.symm ▸ Nat.le_add_right (p*p) (m*m) : p*p ≤ E*E)) (Nat.lt_of_lt_of_le a b)
  have upper := Nat.mul_le_mul_right T bound
  exact Nat.le_of_mul_le_mul_left (flight.symm ▸ upper : E*L ≤ E*T) positive

-- Signed advance = light travel time minus particle time, plus net timing error.
theorem minimumBias (E p m L T : Nat) (reading bias : Int)
    (positive : 0 < E) (shell : E*E = p*p + m*m) (flight : E*L = p*T)
    (measurement : reading = (L : Int) - T + bias) : reading ≤ bias := by
  have h := causal E p m L T positive shell flight
  omega

def Compatible (reading maxBias : Int) : Bool := decide (reading ≤ maxBias)

theorem rejectionSound (E p m L T : Nat) (reading bias cap : Int)
    (positive : 0 < E) (shell : E*E = p*p + m*m) (flight : E*L = p*T)
    (measurement : reading = (L : Int) - T + bias) (limit : bias ≤ cap)
    (reject : Compatible reading cap = false) : False := by
  have necessary := minimumBias E p m L T reading bias positive shell flight measurement
  simp [Compatible] at reject
  omega

end ScienceLean.Kinematics
