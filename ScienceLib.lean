import Kinematics
import Statistics
import PaperStats
import ChiSquare
import Conservation
import Bounds
import Laws

namespace ScienceLib

/-- With constant natural-number speeds, gap+1 ticks suffice to pass. -/
theorem overtakes (fast slow gap : Nat) (h : slow < fast) :
    ∃ t : Nat, gap + slow*t < fast*t := by
  refine ⟨gap+1, ?_⟩
  have bound := Nat.mul_le_mul_right (gap+1) (show slow+1 ≤ fast from h)
  rw [Nat.add_mul, Nat.one_mul] at bound
  omega

/-- Uniform gravity, no drag, same positive mass in F=ma and F=mg. -/
theorem freeFall (mass acceleration gravity : Nat) (positive : 0 < mass)
    (balance : mass*acceleration = mass*gravity) : acceleration = gravity := by
  exact Nat.eq_of_mul_eq_mul_left positive balance

end ScienceLib
