import Lean
namespace ScienceLeanCertificate
open Lean (Rat mkRat)

def divide (a b : Rat) : Option Rat :=
  if b == 0 then none else some (a / b)

def within (result : Option Rat) (predicted observed err : Rat) : Bool :=
  result == some predicted && 0 <= err && observed - err <= predicted && predicted <= observed + err

-- x0: base (m)
-- x1: height (m)
-- Output unit: m²
def model (x0 x1 : Rat) : Option Rat := do
  return ((mkRat (1) 2) * (x0 * x1))
theorem model_spec (x0 x1 : Rat) :
    model x0 x1 = (some ((mkRat (1) 2) * (x0 * x1))) := by
  rfl
#print axioms model_spec
-- Integer fractions: scale all input numerators; interpret only where defined.
def num (_x0 _d0 _x1 _d1 : Int) : Int := ((1 : Int) * (_x0 * _x1))
theorem scale_num (_x0 _d0 _x1 _d1 k : Int) : num (k * _x0) _d0 (k * _x1) _d1 = (k * (k * num _x0 _d0 _x1 _d1)) := by
  simp only [num, Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
#print axioms scale_num
def den (_x0 _d0 _x1 _d1 : Int) : Int := ((2 : Int) * (_d0 * _d1))
theorem scale_den (_x0 _d0 _x1 _d1 k : Int) : den (k * _x0) _d0 (k * _x1) _d1 = den _x0 _d0 _x1 _d1 := by
  rfl
#print axioms scale_den
theorem fit_1_ok : within (model (mkRat (3) 1) (mkRat (4) 1)) (mkRat (6) 1) (mkRat (6) 1) (mkRat (0) 1) = true := by decide
#print axioms fit_1_ok
theorem fit_2_ok : within (model (mkRat (5) 1) (mkRat (6) 1)) (mkRat (15) 1) (mkRat (15) 1) (mkRat (0) 1) = true := by decide
#print axioms fit_2_ok
theorem fit_3_ok : within (model (mkRat (0) 1) (mkRat (8) 1)) (mkRat (0) 1) (mkRat (0) 1) (mkRat (0) 1) = true := by decide
#print axioms fit_3_ok
theorem holdout_ok : within (model (mkRat (7) 1) (mkRat (3) 1)) (mkRat (21) 2) (mkRat (21) 2) (mkRat (0) 1) = true := by decide
#print axioms holdout_ok
end ScienceLeanCertificate
