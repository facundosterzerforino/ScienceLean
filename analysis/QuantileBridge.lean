import Quantile
import PaperStats
import IntegralBridge
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace ScienceLib.ChiSquare.Analysis

private theorem valStrict {x y : Q} (h : cross x y = false) : val y < val x := by
  simp only [cross, decide_eq_false_iff_not, not_le] at h
  rw [val, val, div_lt_div_iff (by exact_mod_cast y.pos) (by exact_mod_cast x.pos)]
  exact_mod_cast h

-- Keep the original box on both sides of the limit. Strict comparisons
-- against a sequence alone would not imply a strict inequality at its limit.
private theorem limitBox {d w : ℕ} (hd : 0 < d) (hw : w ≤ 40000000) :
    let b := box w w d
    let z := cdf d (whole w) ^ 2
    z * val b.dl ≤ val b.nu ∧ val b.nl ≤ z * val b.du := by
  let b := box w w d
  let x := whole w
  have h : ScienceLib.ChiSquare.le x (whole 40000000) := by simpa [x,le,whole] using hw
  have ev : ∀ᶠ n in atTop, ratio d x n * val b.dl ≤ val b.nu ∧
      val b.nl ≤ ratio d x n * val b.du := by
    filter_upwards [eventually_ge_atTop depth] with n hn
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    obtain ⟨nl,nu,dl,du⟩ := boxSound (reflQ x) (reflQ x) h d m
    let z := pairAt d x (depth+m)
    have pos : 0 < val z.2 := div_pos (Nat.cast_pos.mpr (positiveDen d x _)) (Nat.cast_pos.mpr z.2.pos)
    have mul : ratio d x (depth+m) * val z.2 = val z.1 := ((div_eq_iff pos.ne').mp (rfl : val z.1 / val z.2 = val z.1 / val z.2)).symm
    have nn : 0 ≤ ratio d x (depth+m) := div_nonneg (val_nonneg _) pos.le
    constructor
    · exact (mul_le_mul_of_nonneg_left (valLe dl) nn).trans (mul.le.trans (valLe nu))
    · exact (valLe nl).trans (mul.ge.trans (mul_le_mul_of_nonneg_left (valLe du) nn))
  exact ⟨le_of_tendsto ((pair_limit hd x).mul_const (val b.dl)) (ev.mono fun _ t => t.1),
    ge_of_tendsto ((pair_limit hd x).mul_const (val b.du)) (ev.mono fun _ t => t.2)⟩

private theorem gammaPiece {s a b : ℝ} (hs : 0 < s) (ha : 0 ≤ a) :
    IntegrableOn (fun t : ℝ => exp (-t) * t ^ (s-1)) (Ioc a b) volume :=
  (Real.GammaIntegral_convergent hs).mono_set fun _ hx => ha.trans_lt hx.1

private theorem lowerStrict {s a b : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (hab : a < b) :
    lower s a < lower s b := by
  let f := fun t : ℝ => exp (-t) * t ^ (s-1)
  have hf : ∀ t ∈ Ioc a b, 0 < f t := fun t ht =>
    mul_pos (exp_pos _) (rpow_pos_of_pos (ha.trans_lt ht.1) _)
  have hi : IntegrableOn f (Ioc a b) volume := gammaPiece hs ha
  have hn : 0 ≤ᶠ[ae (volume.restrict (Ioc a b))] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using (hf t ht).le
  have hp : 0 < ∫ t in a..b, f t := by
    rw [intervalIntegral.integral_of_le hab.le, setIntegral_pos_iff_support_of_nonneg_ae hn hi]
    have sub : Ioc a b ⊆ Function.support f := fun t ht => (hf t ht).ne'
    rw [inter_eq_self_of_subset_right sub, Real.volume_Ioc, ENNReal.ofReal_pos]
    exact sub_pos.mpr hab
  have ia : IntervalIntegrable f volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mpr (gammaPiece hs le_rfl)
  have ib := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr hi
  change (∫ t in (0:ℝ)..a, f t) < ∫ t in (0:ℝ)..b, f t
  rw [← intervalIntegral.integral_add_adjacent_intervals ia ib]
  exact lt_add_of_pos_right _ hp

theorem survival_strict {d : ℕ} (hd : 0 < d) : StrictAntiOn (survival d) (Ici 0) := by
  intro a ha b _ hab
  have hs : 0 < (d:ℝ)/2 := by positivity
  exact sub_lt_sub_left ((div_lt_div_right (Gamma_pos_of_pos hs)).mpr
    (lowerStrict hs (div_nonneg ha (by norm_num)) ((div_lt_div_right (by norm_num : (0:ℝ) < 2)).mpr hab))) _

private theorem survCont {d : ℕ} (hd : 0 < d) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ContinuousOn (survival d) (Icc a b) := by
  have hs : 0 < (d:ℝ)/2 := by positivity
  have hb : 0 ≤ b/2 := by linarith
  have ig := gammaPiece (a := 0) (b := b/2) hs le_rfl
  have cont := intervalIntegral.continuousOn_primitive_interval
    (show IntegrableOn (fun t : ℝ => exp (-t) * t ^ ((d:ℝ)/2-1)) (uIcc 0 (b/2)) volume by
      rw [uIcc_of_le hb]; exact integrableOn_Icc_iff_integrableOn_Ioc.mpr ig)
  rw [uIcc_of_le hb] at cont
  have m : MapsTo (fun t : ℝ => t/2) (Icc a b) (Icc 0 (b/2)) := by
    intro t ht; change 0 ≤ t/2 ∧ t/2 ≤ b/2; constructor <;> linarith [ht.1,ht.2]
  have prim := cont.comp (continuousOn_id.div_const 2) m
  exact continuousOn_const.sub (prim.div_const (Gamma (d/2)))
private theorem atTick (d w : ℕ) : survival d (w / (scale:ℝ)) = 1 - cdf d (whole w) := by
  rw [survival, cdf, zed, val_whole, div_div, mul_comm (scale:ℝ)]

private theorem sides {d a l u : ℕ} (hd : 0 < d) (ha : a ≤ scale) (hl : l ≤ 40000000)
    (hu : u ≤ 40000000) (left : leftOfCritical d a l = true) (right : rightOfCritical d a u = true) :
    survival d (u / (scale:ℝ)) < a / (scale:ℝ) ∧ a / (scale:ℝ) < survival d (l / (scale:ℝ)) := by
  simp only [leftOfCritical,rightOfCritical,Bool.not_eq_true'] at left right
  have low := lt_of_le_of_lt (limitBox hd hl).1 (valStrict left)
  have high := lt_of_lt_of_le (valStrict right) (limitBox hd hu).2
  rw [val_mul, cutVal ha] at low high
  have h1 := lt_of_mul_lt_mul_right low (val_nonneg _)
  have h2 := lt_of_mul_lt_mul_right high (val_nonneg _)
  have cap : (a:ℝ)/scale ≤ 1 := (div_le_one (by norm_num [scale] : (0:ℝ) < scale)).mpr (by exact_mod_cast ha)
  rw [atTick, atTick]
  constructor
  · nlinarith [(cdfBounds hd (whole u)).1]
  · nlinarith [(cdfBounds hd (whole l)).1]

/-- The certificate identifies a unique nonnegative real critical statistic.
    The endpoints are strict; no interpolation or rounding assumption is used. -/
theorem real_critical {d a l u : ℕ} (ok : checkCritical d a l u = true) :
    ∃ q : ℝ, (l:ℝ)/scale < q ∧ q < (u:ℝ)/scale ∧ survival d q = (a:ℝ)/scale ∧
      ∀ x : ℝ, 0 ≤ x → survival d x = (a:ℝ)/scale → x = q := by
  simp only [checkCritical, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨hd,_⟩,_⟩,ha⟩,lu⟩,cap⟩,left⟩,right⟩ := ok
  have h := sides hd ha.le (lu.le.trans cap) cap left right
  have hl : (0:ℝ) ≤ l / (scale:ℝ) := by positivity
  have hb : l / (scale:ℝ) ≤ u / (scale:ℝ) := div_le_div_of_nonneg_right
    (by exact_mod_cast lu.le) (by positivity)
  obtain ⟨q,inside,eq⟩ := intermediate_value_Ioo' hb (survCont hd hl hb) h
  exact ⟨q,inside.1,inside.2,eq,fun x hx he =>
    (survival_strict hd).injOn hx (hl.trans inside.1.le) (he.trans eq.symm)⟩

theorem real_quantile {d a l u : ℕ} (out : quantile d a = some (l,u)) :
    ∃ q : ℝ, (l:ℝ)/scale < q ∧ q < (u:ℝ)/scale ∧ survival d q = (a:ℝ)/scale ∧
      ∀ x : ℝ, 0 ≤ x → survival d x = (a:ℝ)/scale → x = q :=
  real_critical (quantileSound out)

-- Check the actual table, not an independent copy. Each of the ten
-- kernel reductions verifies the two ends of the half-thousandth band.
private def rowOK (d : ℕ) : Bool :=
  match PaperStats.critical95 d with
  | none => false
  | some c => checkCritical d 50000 (1000*c-500) (1000*c+500)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem tableOK {d : ℕ} (hd : 1 ≤ d) (hu : d ≤ 10) : rowOK d = true := by
  interval_cases d <;> decide

theorem critical95_correct {d c : ℕ} (hd : 1 ≤ d) (hu : d ≤ 10)
    (tab : PaperStats.critical95 d = some c) :
    ∃ q : ℝ, ((1000*c-500:ℕ):ℝ)/scale < q ∧ q < ((1000*c+500:ℕ):ℝ)/scale ∧
      survival d q = (50000:ℝ)/scale ∧ ∀ x : ℝ, 0 ≤ x → survival d x = (50000:ℝ)/scale → x = q := by
  have cert := tableOK hd hu
  unfold rowOK at cert
  rw [tab] at cert
  exact real_critical (d := d) (a := 50000) (l := 1000*c-500) (u := 1000*c+500) cert

/-- The table mode's definite decisions imply strict real inequalities.
    Only the critical value is bounded by 40, not the input statistic. -/
theorem above95_real {d w r c : ℕ} {v : Bool} (hd : 1 ≤ d) (hu : d ≤ 10)
    (tab : PaperStats.critical95 d = some c) (side : PaperStats.above w r c = some v)
    {W : ℝ} (a : ((w-r:ℕ):ℝ)/scale ≤ W) (b : W ≤ ((w+r:ℕ):ℝ)/scale) :
    (v = true → survival d W < (50000:ℝ)/scale) ∧
    (v = false → (50000:ℝ)/scale < survival d W) := by
  obtain ⟨q,lo,hi,eq,_⟩ := critical95_correct hd hu tab
  have hs : (0:ℝ) < scale := by norm_num [scale]
  have hq : 0 ≤ q := le_trans (div_nonneg (Nat.cast_nonneg (1000*c-500)) hs.le) lo.le
  have hw : 0 ≤ W := le_trans (div_nonneg (Nat.cast_nonneg (w-r)) hs.le) a
  rw [← eq]
  unfold PaperStats.above at side
  split at side
  · cases side
    have gap : 1000*c+500 < w-r := by omega
    have sep : ((1000*c+500:ℕ):ℝ)/scale < ((w-r:ℕ):ℝ)/scale :=
      (div_lt_div_right hs).mpr (by exact_mod_cast gap)
    exact ⟨fun _ => survival_strict hd hq hw (hi.trans (sep.trans_le a)), fun h => by cases h⟩
  · split at side
    · cases side
      have gap : w+r < 1000*c-500 := by omega
      have sep : ((w+r:ℕ):ℝ)/scale < ((1000*c-500:ℕ):ℝ)/scale :=
        (div_lt_div_right hs).mpr (by exact_mod_cast gap)
      exact ⟨(fun h => by cases h), fun _ => survival_strict hd hw hq ((b.trans_lt sep).trans lo)⟩
    · cases side

end ScienceLib.ChiSquare.Analysis
