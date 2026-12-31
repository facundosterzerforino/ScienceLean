import QuantileBridge
open ScienceLib.ChiSquare ScienceLib.ChiSquare.Analysis

example {d a l u : ℕ} (out : quantile d a = some (l,u)) :
    ∃ q : ℝ, (l:ℝ)/scale < q ∧ q < (u:ℝ)/scale ∧ survival d q = (a:ℝ)/scale ∧
      ∀ x : ℝ, 0 ≤ x → survival d x = (a:ℝ)/scale → x = q := real_quantile out
#print axioms valLe
#print axioms cutVal
#print axioms cdfBounds
#print axioms real_quantile
#print axioms real_critical
#print axioms survival_strict
#print axioms critical95_correct
#print axioms above95_real
example {W : ℝ} (h : (5092500:ℝ)/1000000 ≤ W) (k : W ≤ (5093500:ℝ)/1000000) :
    0.05 < survival 2 W := by
  have H := above95_real (d := 2) (w := 5093000) (r := 500) (c := 5991) (v := false)
    (by decide) (by decide) (by decide) (by decide) h k
  convert H.2 rfl using 1
  norm_num [scale]
