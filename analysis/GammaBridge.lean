import ChiSquare
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic
open Real MeasureTheory Filter Set
open scoped Topology

noncomputable section
namespace ScienceLib.ChiSquare.Analysis

-- Interpret the *actual* positive fractions and series from ChiSquare.lean.
def val (x : Q) : ℝ := x.n / (x.d : ℝ)
@[simp] theorem val_whole (n : ℕ) : val (whole n) = n := by simp [val, whole]
@[simp] theorem val_mul (x y : Q) : val (mul x y) = val x * val y := by
  simp [val, mul, div_mul_div_comm]
@[simp] theorem val_inc (x : Q) : val (inc x) = 1 + val x := by
  have h : (x.d : ℝ) ≠ 0 := by exact_mod_cast x.pos.ne'
  simp [val, inc, add_div, h]
theorem val_nonneg (x : Q) : 0 ≤ val x := by unfold val; positivity

def lower (s z : ℝ) := ∫ t in (0:ℝ)..z, Real.exp (-t) * t ^ (s-1)

private theorem lowerCast (s z : ℝ) (hz : 0 ≤ z) :
    (lower s z : ℂ) = Complex.partialGamma s z := by
  unfold lower Complex.partialGamma
  rw [← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hz] at ht
  simp only [Complex.ofReal_mul, Complex.ofReal_cpow ht.1, Complex.ofReal_sub, Complex.ofReal_one]

theorem lowerStep {s z : ℝ} (hs : 0 < s) (hz : 0 ≤ z) :
    lower (s+1) z = s * lower s z - exp (-z) * z^s := by
  apply Complex.ofReal_injective
  rw [lowerCast _ _ hz, Complex.ofReal_sub, Complex.ofReal_mul, lowerCast _ _ hz,
      Complex.ofReal_mul, Complex.ofReal_cpow hz, Complex.ofReal_add, Complex.ofReal_one]
  exact Complex.partialGamma_add_one (by simpa) hz

theorem lowerBound {s z : ℝ} (hs : 0 < s) (hz : 0 ≤ z) :
    0 ≤ lower s z ∧ lower s z ≤ z^s / s := by
  have h := (intervalIntegrable_iff_integrableOn_Ioc_of_le hz).mpr
    ((Real.GammaIntegral_convergent hs).mono_set Ioc_subset_Ioi_self)
  have g : IntervalIntegrable (fun t : ℝ => t^(s-1)) volume 0 z :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  constructor
  · exact intervalIntegral.integral_nonneg hz (fun t ht =>
      mul_nonneg (exp_pos _).le (rpow_nonneg ht.1 _))
  · have v := intervalIntegral.integral_mono_on hz h g (fun t ht =>
      mul_le_of_le_one_left (rpow_nonneg ht.1 _) (exp_le_one_iff.mpr (neg_nonpos.mpr ht.1)))
    rw [integral_rpow (Or.inl (by linarith)), sub_add_cancel, zero_rpow hs.ne', sub_zero] at v
    exact v

def target (s z : ℝ) :=
  if z = 0 then 1 else if s = 0 then exp z else s * lower s z * exp z / z^s

theorem targetStep {s z : ℝ} (hs : 0 ≤ s) (hz : 0 ≤ z) :
    target s z = 1 + z/(s+1) * target (s+1) z := by
  rcases hz.eq_or_lt with he|hz
  · subst z; simp [target]
  have hp : 0 < s+1 := by linarith
  have hpow := Real.rpow_pos_of_pos hz s
  simp only [target, if_neg hz.ne', if_neg hp.ne']
  rcases hs.eq_or_lt with he|hs
  · subst s
    have h1 : lower 1 z = 1 - exp (-z) := by
      simp only [lower, sub_self, Real.rpow_zero, mul_one]
      rw [intervalIntegral.integral_comp_neg Real.exp, integral_exp, neg_zero, exp_zero]
    simp only [if_pos rfl, zero_add, h1, Real.rpow_one, exp_neg]
    field_simp
  · rw [if_neg hs.ne', lowerStep hs hz.le, rpow_add_one hz.ne', exp_neg]
    field_simp; ring

theorem targetBound {s z : ℝ} (hs : 0 ≤ s) (hz : 0 ≤ z) :
    |1 - target s z| ≤ 1 + exp z := by
  have h := exp_pos z
  unfold target
  rw [abs_le]
  split
  · constructor <;> linarith
  split
  · constructor <;> linarith
  rename_i hn hne
  have hp : 0 < s := lt_of_le_of_ne hs (Ne.symm hne)
  have hpow := Real.rpow_pos_of_pos (lt_of_le_of_ne hz (Ne.symm hn)) s
  obtain ⟨lo,hi⟩ := lowerBound hp hz
  have up : s * lower s z * exp z / z ^ s ≤ exp z := by
    rw [div_le_iff hpow, mul_comm (exp z)]
    exact mul_le_mul_of_nonneg_right (by rw [mul_comm]; exact (le_div_iff hp).mp hi) h.le
  have low : 0 ≤ s * lower s z * exp z / z ^ s := by positivity
  constructor <;> linarith

def zed (x : Q) : ℝ := val x / (2 * scale)

theorem zpos (x : Q) : 0 ≤ zed x := div_nonneg (val_nonneg x) (by norm_num [scale])

theorem valStep (d k : ℕ) (x : Q) :
    val (step d x k) = zed x / ((d : ℝ)/2 + k + 1) := by
  simp only [step, val, zed, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  rw [div_div, div_div]
  congr 1
  ring

-- The denominator grows at least as fast as a factorial. This bound is
-- uniform over the offset k after moving its factorial to the RHS.
theorem series_error (d : ℕ) (x : Q) (k n : ℕ) :
    |val (series (step d x) k (whole 1) n) - target ((d:ℝ)/2 + k) (zed x)| *
      ((k+n).factorial : ℝ) ≤ (1+exp (zed x)) * zed x^n * k.factorial := by
  have hz := zpos x
  induction n generalizing k with
  | zero =>
    simp only [series, val_whole, Nat.cast_one, pow_zero, mul_one, Nat.add_zero]
    exact mul_le_mul_of_nonneg_right (targetBound (by positivity) hz) (by positivity)
  | succ n ih =>
    have step := ih (k+1)
    rw [show k+1+n = k+n.succ by omega, Nat.cast_add, Nat.cast_one, ← add_assoc,
       Nat.factorial_succ k, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at step
    have ha : 0 ≤ (d : ℝ)/2 + k := by positivity
    have hp : 0 < (d : ℝ)/2 + k + 1 := by positivity
    rw [series, val_inc, val_mul, valStep, targetStep ha hz,
        add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg (div_nonneg hz hp.le)]
    rw [mul_assoc, mul_comm (zed x / _), ← mul_div_assoc, div_le_iff hp]
    have hk : (k : ℝ)+1 ≤ (d:ℝ)/2 + k + 1 := add_le_add_right (le_add_of_nonneg_left (by positivity)) 1
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_right step hz
      _ = (1+exp (zed x)) * zed x^n.succ * (k.factorial : ℝ) * ((k:ℝ)+1) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hk (by positivity)

theorem series_limit (d : ℕ) (x : Q) :
    Tendsto (fun n => val (truncSum (step d x) n)) atTop
      (𝓝 (target ((d : ℝ)/2) (zed x))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have t := (Real.tendsto_pow_div_factorial_atTop (zed x)).const_mul (1+exp (zed x))
  rw [mul_zero] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t (fun n => norm_nonneg _) ?_
  intro n
  simp only [Real.norm_eq_abs, ← mul_div_assoc, truncSum]
  rw [le_div_iff (by positivity : (0:ℝ) < n.factorial)]
  simpa using series_error d x 0 n

end ScienceLib.ChiSquare.Analysis
