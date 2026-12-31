import GammaBridge
open Real Filter Set
open scoped Topology
noncomputable section
namespace ScienceLib.ChiSquare.Analysis

-- Integrate the error twice, using the sine parametrization on [0,π/6].
private def c : ℕ → ℝ
  | 0 => 1
  | n+1 => c n * (2*n+1) / (2*n+2)
private def term (k : ℕ) (t : ℝ) := c k / (2*k+1) * sin t ^ (2*k+1)
private def poly : ℕ → ℝ → ℝ
  | 0 => sin
  | n+1 => fun t => poly n t + term (n+1) t
private def slope : ℕ → ℝ → ℝ
  | 0 => cos
  | n+1 => fun t => slope n t + c (n+1) * sin t ^ (2*(n+1)) * cos t

private theorem derivPoly (n : ℕ) (t : ℝ) : HasDerivAt (poly n) (slope n t) t := by
  induction n with
  | zero => exact hasDerivAt_sin t
  | succ n ih =>
    rw [poly, slope]
    apply ih.add
    unfold term
    convert ((Real.hasDerivAt_sin t).pow (2*(n+1)+1)).const_mul (c (n+1) / (2*((n:ℝ)+1)+1)) using 1
    · push_cast; rfl
    · simp only [Nat.add_sub_cancel]; push_cast; field_simp; ring

private def err (n : ℕ) (t : ℝ) := -(c n * (2*n+1) * sin t ^ (2*n+1))
private theorem derivSlope (n : ℕ) (t : ℝ) : HasDerivAt (slope n) (err n t) t := by
  induction n with
  | zero => simpa [err, c, slope] using hasDerivAt_cos t
  | succ n ih =>
    rw [slope]
    convert ih.add ((((hasDerivAt_sin t).pow (2*(n+1))).const_mul (c (n+1))).mul
      (hasDerivAt_cos t)) using 1
    unfold err
    rw [show 2*(n+1)-1 = 2*n+1 by omega, show 2*(n+1)+1 = 2*n+1+2 by omega,
        show 2*(n+1) = 2*n+1+1 by omega, pow_succ _ (2*n+1), pow_add _ (2*n+1) 2, c]
    push_cast
    have h := Real.cos_sq' t
    field_simp
    ring_nf
    rw [h]
    ring

private theorem arcStep (k : ℕ) :
    term (k+1) (π/6) = term k (π/6) * val (arc k) := by
  simp only [term, sin_pi_div_six, val, arc, c, show 2*(k+1)+1 = 2*k+1+2 by omega,
    pow_add _ (2*k+1) 2]
  push_cast
  field_simp
  ring

private theorem expand (k n : ℕ) :
    term k (π/6) * (val (series arc k (whole 1) (n+1)) - val (series arc k (whole 1) n)) =
      term (k+n+1) (π/6) := by
  induction n generalizing k with
  | zero => simp [series, arcStep]
  | succ n ih =>
    rw [series, show series arc k (whole 1) (n+1) = inc (mul (arc k) (series arc (k+1) (whole 1) n)) by rfl, val_inc, val_inc, val_mul, val_mul,
        add_sub_add_left_eq_sub, ← mul_sub, ← mul_assoc, ← arcStep, ih]
    congr 2; omega

private theorem atSixth (n : ℕ) : val (truncSum arc n) = 2 * poly n (π/6) := by
  induction n with
  | zero => norm_num [truncSum, series, poly, sin_pi_div_six]
  | succ n ih =>
    have he := expand 0 n
    rw [Nat.zero_add, show term 0 (π/6) = 1/2 by norm_num [term,c,sin_pi_div_six]] at he
    unfold truncSum at *
    rw [poly]
    linarith

private theorem coeff (n : ℕ) : 0 ≤ c n ∧ c n ≤ 1 := by
  induction n with
  | zero => simp [c]
  | succ n ih =>
    rw [c]
    constructor
    · exact div_nonneg (mul_nonneg ih.1 (by positivity)) (by positivity)
    · rw [div_le_iff (by positivity : (0:ℝ) < 2*n+2)]
      nlinarith [mul_le_mul_of_nonneg_right ih.2 (show 0 ≤ (2:ℝ)*n+1 by positivity)]

private theorem small (n : ℕ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) (π/6)) :
    ‖err n t‖ ≤ (1/2:ℝ)^n := by
  have hn := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, pi_pos])
  have hu := sin_le_sin_of_le_of_le_pi_div_two (by linarith [ht.1,pi_pos] : -(π/2) ≤ t)
    (by linarith [pi_pos] : π/6 ≤ π/2) ht.2
  rw [sin_pi_div_six] at hu
  have bound : (2:ℝ)*n+1 ≤ 2^(n+1) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ _ (n+1)]
      rw [pow_succ _ n] at ih ⊢
      push_cast
      linarith [one_le_pow_of_one_le (by norm_num : (1:ℝ) ≤ 2) n]
  have hc := coeff n
  rw [err, norm_neg, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
    (mul_nonneg hc.1 (by positivity)) (pow_nonneg hn _))]
  calc
    _ ≤ 2^(n+1) * (1/2:ℝ)^(2*n+1) := mul_le_mul
      ((mul_le_of_le_one_left (by positivity) hc.2).trans bound)
      (pow_le_pow_left hn hu _) (by positivity) (by positivity)
    _ = _ := by rw [show 2*n+1 = n+1+n by omega, pow_add (1/2:ℝ) (n+1) n, ← mul_assoc, ← mul_pow]; norm_num

private theorem zeroSlope (n : ℕ) : slope n 0 = 1 ∧ poly n 0 = 0 := by
  induction n with
  | zero => simp [slope,poly]
  | succ n ih => simp [slope,poly,term,ih.1,ih.2]

private theorem twice {f g : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ t, HasDerivAt f (g t) t) (h0 : f 0 = 0)
    (hg : ∀ t ∈ Icc (0:ℝ) (π/6), ‖g t‖ ≤ C) :
    ∀ t ∈ Icc (0:ℝ) (π/6), ‖f t‖ ≤ C * (π/6) := by
  intro t ht
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hf x).hasDerivWithinAt) hg (convex_Icc _ _)
    (left_mem_Icc.mpr (by positivity)) ht
  rw [h0, sub_zero, sub_zero, Real.norm_eq_abs t, abs_of_nonneg ht.1] at h
  exact h.trans (mul_le_mul_of_nonneg_left ht.2 hC)

theorem arc_limit : Tendsto (fun n => val (truncSum arc n)) atTop (𝓝 (π/3)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have t := (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_const (π/6)).mul_const (π/6)).const_mul 2
  simp only [zero_mul, mul_zero] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t (fun n => norm_nonneg _) ?_
  intro n
  have h := twice (by positivity) (fun t => (derivSlope n t).sub_const 1)
    (by simp [(zeroSlope n).1]) (small n)
  have h' := twice (by positivity) (fun t => (derivPoly n t).sub (hasDerivAt_id' t))
    (by simp [(zeroSlope n).2]) h (π/6) (right_mem_Icc.mpr (by positivity))
  simp only [atSixth, show 2 * poly n (π/6) - π/3 = 2 * (poly n (π/6) - π/6) by ring,
    norm_mul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left h' (by norm_num)

end ScienceLib.ChiSquare.Analysis
