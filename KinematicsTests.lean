import Kinematics
open ScienceLean.Kinematics

-- Positive apparent advance, no offset allowed.
example : ¬ Compatible 607 0 := by decide
-- Delayed arrival, exact light speed, and a bound allowing the full offset.
example : Compatible (-21) 0 := by decide
example : Compatible 0 0 := by decide
example : Compatible 607 607 := by decide
example : ¬ Compatible 1 0 := by decide
#print axioms causal
#print axioms minimumBias
#print axioms rejectionSound
