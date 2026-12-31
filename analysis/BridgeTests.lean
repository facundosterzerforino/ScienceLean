import IntegralBridge
open ScienceLib.ChiSquare ScienceLib.ChiSquare.Analysis
open Filter Real
open scoped Topology

example (d : ℕ) (x : Q) :
    Tendsto (fun n => val (truncSum (step d x) n)) atTop
      (𝓝 (target ((d : ℝ) / 2) (val x / (2 * scale)))) := by
  exact series_limit d x
#print axioms series_limit
example : Tendsto (fun n => val (truncSum arc n)) atTop (𝓝 (π/3)) := arc_limit
#print axioms arc_limit
#print axioms pair_limit
#print axioms integral_enclosure
example {w h d l u : ℕ} (ok : verify w h d l u = true) :
    (l:ℝ) / scale ≤ 1 - lower ((d:ℝ)/2) (zed (whole w)) / Gamma ((d:ℝ)/2) ∧
    1 - lower ((d:ℝ)/2) (zed (whole w)) / Gamma ((d:ℝ)/2) ≤ (u:ℝ) / scale := by
  exact integral_enclosure (certifySound ok) (x := whole w)
    (by simp [ScienceLib.ChiSquare.le, whole]) (by simp [ScienceLib.ChiSquare.le, whole])
#print axioms real_band
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem interaction : (78355:ℝ)/1000000 ≤ survival 2 (5093/1000) ∧
    survival 2 (5093/1000) ≤ (78356:ℝ)/1000000 := by
  have hc : Encloses 5093000 0 2 78355 78356 := certifySound (by decide)
  exact real_band hc (by norm_num [scale]) (by norm_num [scale])
#print axioms interaction
