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
theorem fit_1_ok : within (model (mkRat (3) 1) (mkRat (4) 1)) (mkRat (6) 1) (mkRat (6) 1) (mkRat (0) 1) = true := by decide
#print axioms fit_1_ok
theorem fit_2_ok : within (model (mkRat (5) 1) (mkRat (6) 1)) (mkRat (15) 1) (mkRat (15) 1) (mkRat (0) 1) = true := by decide
#print axioms fit_2_ok
theorem fit_3_ok : within (model (mkRat (0) 1) (mkRat (8) 1)) (mkRat (0) 1) (mkRat (0) 1) (mkRat (0) 1) = true := by decide
#print axioms fit_3_ok
theorem holdout_ok : within (model (mkRat (7) 1) (mkRat (3) 1)) (mkRat (21) 2) (mkRat (21) 2) (mkRat (0) 1) = true := by decide
#print axioms holdout_ok
end ScienceLeanCertificate
