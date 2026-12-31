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
#print axioms real_total
#print axioms real_side
example {w h d l u a : ℕ} (out : enclose w h d = some (l,u))
    (side : sideP l u a = some false) {W : ℝ}
    (lo : ((w-h:ℕ):ℝ)/scale ≤ W) (hi : W ≤ ((w+h:ℕ):ℝ)/scale) :
    (a:ℝ)/scale < survival d W := by
  exact (real_side out side lo hi).2 rfl
#print axioms real_disjoint
-- Also exercise the other side of the disjunction: the printed p is too high.
example {w h d l u p r : ℕ} (env : Encloses w h d l u) (high : u+r < p)
    {W P : ℝ} (ha : ((w-h:ℕ):ℝ)/scale ≤ W) (hb : W ≤ ((w+h:ℕ):ℝ)/scale)
    (hp : ((p-r:ℕ):ℝ)/scale ≤ P) (hq : P ≤ ((p+r:ℕ):ℝ)/scale) :
    survival d W ≠ P := real_disjoint env (Or.inr high) ha hb hp hq
