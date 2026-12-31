import ArcBridge
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace ScienceLib.ChiSquare.Analysis

def cdf (d : ℕ) (x : Q) := lower ((d:ℝ)/2) (zed x) / Gamma ((d:ℝ)/2)
private def parity (d : ℕ) : ℝ := if d%2 = 0 then 1 else π/2

private theorem normalizer (d : ℕ) :
    (doubleFact d : ℝ)^2 * parity d = 2^d * Gamma ((d:ℝ)/2+1)^2 := by
  induction d using Nat.twoStepInduction with
  | H1 => norm_num [parity, doubleFact, Gamma_one]
  | H2 =>
    rw [Nat.cast_one, Gamma_add_one (by norm_num : (1:ℝ)/2 ≠ 0), Gamma_one_half_eq,
      mul_pow, Real.sq_sqrt pi_pos.le]
    norm_num [doubleFact, parity]; ring
  | H3 n ih _ =>
    change (doubleFact (n+2) : ℝ)^2 * parity (n+2) = 2^(n+2) * Gamma (((n+2:ℕ):ℝ)/2+1)^2
    rw [doubleFact, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
      show parity (n+2) = parity n by simp [parity, Nat.add_mod], mul_pow, mul_assoc, ih,
      show ((n:ℝ)+2)/2 = n/2+1 by ring, Gamma_add_one (by positivity : (n:ℝ)/2+1 ≠ 0), pow_add]
    ring

private theorem prodVal (x : Q) (d : ℕ) : val (product x d) = val x ^ d := by
  induction d with
  | zero => simp [product]
  | succ n ih => simp [product, ih, pow_succ, mul_comm]

private theorem normLimit (d : ℕ) :
    Tendsto (fun n => val (ScienceLib.ChiSquare.norm d (truncSum arc n))) atTop (𝓝 (parity d)) := by
  by_cases h : d % 2 = 0
  · simp [ScienceLib.ChiSquare.norm, h, parity, tendsto_const_nhds]
  · have t := arc_limit.const_mul ((3:ℝ)/2)
    rw [show (3:ℝ)/2*(π/3) = π/2 by ring] at t
    simpa [ScienceLib.ChiSquare.norm, h, parity, val, mul, div_mul_div_comm] using t

private theorem algebra {s z : ℝ} (d : ℕ) (hd : 0 < d) (hs : s = d/2) (hz : 0 ≤ z) :
    z^d * target s z ^ 2 / (Gamma (s+1)^2 * exp z ^ 2) = (lower s z / Gamma s)^2 := by
  have hp : 0 < s := hs.symm ▸ (by positivity : (0:ℝ) < d/2)
  rcases hz.eq_or_lt with he|hz
  · subst z; simp [zero_pow hd.ne',lower]
  have h : z^d = (z^s)^2 := by
    rw [← Real.rpow_natCast, show (d:ℝ) = s*2 by linarith, Real.rpow_mul hz.le, Real.rpow_two]
  rw [h, target, if_neg hz.ne', if_neg hp.ne', Gamma_add_one hp.ne']
  field_simp
  ring

def ratio (d : ℕ) (x : Q) (n : ℕ) := val (pairAt d x n).1 / val (pairAt d x n).2

theorem pair_limit {d : ℕ} (hd : 0 < d) (x : Q) :
    Tendsto (ratio d x) atTop (𝓝 (cdf d x ^ 2)) := by
  have tn := ((series_limit d x).pow 2).const_mul (val x ^ d)
  have te := series_limit 0 x
  simp only [Nat.cast_zero, zero_div, show target 0 (zed x) = exp (zed x) by
    by_cases h : zed x = 0 <;> simp [target,h]] at te
  have td := ((te.pow 2).const_mul ((scale:ℝ)^d * (doubleFact d:ℝ)^2)).mul (normLimit d)
  have hd' : 0 < (scale:ℝ)^d * (doubleFact d:ℝ)^2 * exp (zed x)^2 * parity d := by
    rw [mul_right_comm _ (exp _ ^ 2), mul_assoc _ _ (parity d), normalizer]
    have hsc : (0:ℝ) < scale := by norm_num [scale]
    positivity
  have lim := tn.div td hd'.ne'
  have eq : (val x)^d * target ((d:ℝ)/2) (zed x)^2 /
      ((scale:ℝ)^d * (doubleFact d:ℝ)^2 * exp (zed x)^2 * parity d) = cdf d x ^ 2 := by
    rw [mul_right_comm _ (exp _ ^ 2), mul_assoc _ _ (parity d), normalizer, cdf,
      ← algebra d hd rfl (zpos x)]
    generalize target ((d:ℝ)/2) (zed x) = a
    generalize exp (zed x) = b
    rw [zed, div_pow, mul_pow, div_mul_eq_mul_div, div_div]
    ring
  rw [eq] at lim
  change Tendsto (fun n => ratio d x n) _ _
  simpa only [ratio, pairAt, num, den, val_mul, prodVal, sq, val_whole,
    Nat.cast_mul, Nat.cast_pow, Pi.div_def, Pi.mul_def, pow_two] using lim

private theorem valLe {a b : Q} (hab : ScienceLib.ChiSquare.le a b) : val a ≤ val b := by
  rw [val, val, div_le_div_iff (by exact_mod_cast a.pos) (by exact_mod_cast b.pos)]
  exact_mod_cast hab

private theorem cutVal {p : ℕ} (hp : p ≤ scale) : val (cut p) = (1 - (p:ℝ)/scale)^2 := by
  rw [cut, sq, val_mul, ← pow_two]
  unfold val
  simp only [Nat.cast_sub hp, sub_div, div_self (by norm_num [scale] : (scale:ℝ) ≠ 0)]

private theorem lowerMono {s a b : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (hab : a ≤ b) :
    lower s a ≤ lower s b := by
  rw [lower, lower, intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_le (ha.trans hab)]
  apply setIntegral_mono_set ((Real.GammaIntegral_convergent hs).mono_set Ioc_subset_Ioi_self)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg (exp_pos _).le (rpow_nonneg ht.1.le _)
  · exact eventually_of_forall (fun _ h => ⟨h.1, h.2.trans hab⟩)

private theorem cdfBounds {d : ℕ} (hd : 0 < d) (x : Q) : 0 ≤ cdf d x ∧ cdf d x ≤ 1 := by
  have hs : (0:ℝ) < d/2 := by positivity
  have hg := Gamma_pos_of_pos hs
  refine ⟨div_nonneg (lowerBound hs (zpos x)).1 hg.le, (div_le_one hg).mpr ?_⟩
  rw [Real.Gamma_eq_integral hs, lower, intervalIntegral.integral_of_le (zpos x)]
  apply setIntegral_mono_set (Real.GammaIntegral_convergent hs)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (exp_pos _).le (rpow_nonneg (le_of_lt ht) _)
  · exact eventually_of_forall (fun _ ht => ht.1)

theorem integral_enclosure {w h d l u : ℕ} (ok : Encloses w h d l u) {x : Q}
    (hl : ScienceLib.ChiSquare.le (whole (w-h)) x) (hu : ScienceLib.ChiSquare.le x (whole (w+h))) :
    (l:ℝ)/scale ≤ 1 - cdf d x ∧ 1 - cdf d x ≤ (u:ℝ)/scale := by
  obtain ⟨hd,_,hlu,hus,N,hN⟩ := ok
  have lim := pair_limit hd x
  obtain ⟨hn,ho⟩ := cdfBounds hd x
  have pos (n : ℕ) : 0 < val (pairAt d x n).2 :=
    div_pos (Nat.cast_pos.mpr (positiveDen d x n)) (Nat.cast_pos.mpr (pairAt d x n).2.pos)
  have ev := hN x hl hu
  constructor
  · by_cases h0 : l = 0
    · simp [h0,ho]
    have hh : cdf d x ^ 2 ≤ val (cut l) := by
      apply le_of_tendsto lim
      filter_upwards [eventually_ge_atTop N] with n h
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
      have a := valLe ((ev m).1.resolve_left h0)
      rw [val_mul] at a
      exact (div_le_iff (pos _)).mpr a
    rw [cutVal (hlu.trans hus)] at hh
    nlinarith [show (l:ℝ)/scale ≤ 1 from (div_le_one (by norm_num [scale] : (0:ℝ) < scale)).mpr
      (by exact_mod_cast hlu.trans hus)]
  · have hh : val (cut u) ≤ cdf d x ^ 2 := by
      apply ge_of_tendsto lim
      filter_upwards [eventually_ge_atTop N] with n h
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
      have a := valLe (ev m).2
      rw [val_mul] at a
      exact (le_div_iff (pos _)).mpr a
    rw [cutVal hus] at hh
    nlinarith

-- True input W need not be representable as a Q. The scale is on the band,
-- not on W itself. Compare the two rational endpoints by integral monotonicity.
def survival (d : ℕ) (W : ℝ) := 1 - lower ((d:ℝ)/2) (W/2) / Gamma ((d:ℝ)/2)

theorem real_band {w h d l u : ℕ} (ok : Encloses w h d l u) {W : ℝ}
    (left : ((w-h:ℕ):ℝ)/scale ≤ W) (right : W ≤ ((w+h:ℕ):ℝ)/scale) :
    (l:ℝ)/scale ≤ survival d W ∧ survival d W ≤ (u:ℝ)/scale := by
  have hs : (0:ℝ) < d/2 := by have : 0 < d := ok.1; positivity
  have hsc : (0:ℝ) < scale := by norm_num [scale]
  have hm : ScienceLib.ChiSquare.le (whole (w-h)) (whole (w+h)) := by
    simp [ScienceLib.ChiSquare.le,whole]; omega
  have iden (v : ℕ) : zed (whole v) = (v:ℝ)/scale/2 := by rw [zed,val_whole,div_div,mul_comm]
  have h1 := (integral_enclosure ok hm (by simp [ScienceLib.ChiSquare.le])).1
  have h2 := (integral_enclosure ok (by simp [ScienceLib.ChiSquare.le]) hm).2
  unfold cdf at h1 h2
  rw [iden] at h1 h2
  have mono : AntitoneOn (survival d) (Ici (0:ℝ)) := by
    intro a ha b _ hab
    exact sub_le_sub_left (div_le_div_of_nonneg_right
      (lowerMono hs (div_nonneg ha (by norm_num)) (div_le_div_of_nonneg_right hab (by norm_num)))
        (Gamma_pos_of_pos hs).le) _
  have h0 : 0 ≤ ((w-h:ℕ):ℝ)/scale := by positivity
  exact ⟨h1.trans (mono (h0.trans left) ((h0.trans left).trans right) right),
         (mono h0 (h0.trans left) left).trans h2⟩

-- One pair of endpoints for every real W in the band, not a different
-- witness for each possible measurement.
theorem real_total {w h d : ℕ} (hd : 1 ≤ d) (hu : d ≤ 10) (hw : w+h ≤ 40000000) :
    ∃ l u, enclose w h d = some (l,u) ∧ ∀ W : ℝ,
      ((w-h:ℕ):ℝ)/scale ≤ W → W ≤ ((w+h:ℕ):ℝ)/scale →
      (l:ℝ)/scale ≤ survival d W ∧ survival d W ≤ (u:ℝ)/scale := by
  obtain ⟨l,u,out,proof⟩ := encloseTotal hd hu hw
  exact ⟨l,u,out,fun _ lo hi => real_band proof.1 lo hi⟩

-- A definite side has the same meaning for the integral as for the
-- rational test. No converse for an unresolved interval is asserted.
theorem real_side {w h d l u a : ℕ} {v : Bool} (out : enclose w h d = some (l,u))
    (side : sideP l u a = some v) {W : ℝ}
    (lo : ((w-h:ℕ):ℝ)/scale ≤ W) (hi : W ≤ ((w+h:ℕ):ℝ)/scale) :
    (v = true → survival d W ≤ (a:ℝ)/scale) ∧
    (v = false → (a:ℝ)/scale < survival d W) := by
  obtain ⟨low,high⟩ := real_band (encloseSound out) lo hi
  have hs : (0:ℝ) < scale := by norm_num [scale]
  unfold sideP at side
  split at side
  · rename_i hu
    cases side
    exact ⟨fun _ => high.trans (div_le_div_of_nonneg_right (by exact_mod_cast hu) hs.le),
      fun h => by contradiction⟩
  · split at side
    · rename_i hl
      cases side
      exact ⟨fun h => by contradiction, fun _ =>
        lt_of_lt_of_le ((div_lt_div_right hs).mpr (by exact_mod_cast hl)) low⟩
    · cases side

-- The same strict disjunction used by the emitted comparison theorem.
-- P is any real value compatible with the printed probability, not just
-- its decimal midpoint. Closed bands that touch do not imply a mismatch.
theorem real_disjoint {w h d l u p r : ℕ} (env : Encloses w h d l u)
    (gap : p+r < l ∨ u+r < p) {W P : ℝ}
    (a : ((w-h:ℕ):ℝ)/scale ≤ W) (b : W ≤ ((w+h:ℕ):ℝ)/scale)
    (hp : ((p-r:ℕ):ℝ)/scale ≤ P) (hq : P ≤ ((p+r:ℕ):ℝ)/scale) :
    survival d W ≠ P := by
  obtain ⟨low,high⟩ := real_band env a b
  have hs : (0:ℝ) < scale := by norm_num [scale]
  rcases gap with below | above
  · have sep : ((p+r:ℕ):ℝ)/scale < (l:ℝ)/scale :=
      (div_lt_div_right hs).mpr (by exact_mod_cast below)
    exact ne_of_gt (lt_of_le_of_lt hq (lt_of_lt_of_le sep low))
  · have gapNat : u < p-r := by omega
    have sep : (u:ℝ)/scale < ((p-r:ℕ):ℝ)/scale :=
      (div_lt_div_right hs).mpr (by exact_mod_cast gapNat)
    exact ne_of_lt (lt_of_le_of_lt high (lt_of_lt_of_le sep hp))

end ScienceLib.ChiSquare.Analysis
