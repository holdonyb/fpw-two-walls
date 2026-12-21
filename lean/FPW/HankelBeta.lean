import FPW.HankelFlux

/-!
# Exact phase of the logarithmic coefficient

At large |t| the amplitude multiplied by t² differs from (1 − i)|t| by
a bounded quantity. The Gaussian integral of this error is O(1/√r),
so its contribution to the flux vanishes at zero.
-/

open MeasureTheory Filter Complex
open scoped Real Topology

noncomputable section
namespace FPW.Hankel

private def root (s : ℝ) := z s ^ ((↑(1 / 2 : ℝ)) : ℂ)

private theorem root_amp (s : ℝ) : root s * amp s = 1 := by
  rw [root, amp, ← Complex.cpow_add _ _ (z_ne s)]
  simp

private theorem root_sq (s : ℝ) : root s ^ 2 = z s := by
  rw [root, pow_two, ← Complex.cpow_add _ _ (z_ne s)]
  rw [show (↑(1 / 2 : ℝ) : ℂ) + ↑(1 / 2 : ℝ) = 1 by push_cast; ring, Complex.cpow_one]

private theorem root_re (s : ℝ) : 0 ≤ (root s).re := by
  rw [root, Complex.cpow_def_of_ne_zero (z_ne s), Complex.exp_re]
  apply mul_nonneg (Real.exp_pos _).le
  rw [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.log_im,
    mul_zero, zero_add]
  exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith only [Complex.neg_pi_lt_arg (z s)])
    (by linarith only [Complex.arg_le_pi (z s)])

private theorem amp_tail (t : ℝ) :
    ‖(t : ℂ) ^ 2 * amp (t ^ 2) - (1 - I) * (|t| : ℝ)‖ ≤ 2 * ‖1 - I‖ := by
  by_cases ht : t = 0
  · simp [ht]
  let w := (1 + I) * (|t| : ℝ) / 2
  let b := (1 - I) * (|t| : ℝ)
  let q := root (t ^ 2)
  let g := amp (t ^ 2)
  have ht2 : ((|t| : ℝ) : ℂ) ^ 2 = (t : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]
  have hbw : b * w = (t : ℂ) ^ 2 := by
    calc
      _ = (1 - I ^ 2) * ((|t| : ℝ) : ℂ) ^ 2 / 2 := by unfold b w; ring
      _ = _ := by rw [Complex.I_sq, ht2]; ring
  have hw : w ^ 2 + 1 = q ^ 2 := by
    calc
      _ = (1 + 2 * I + I ^ 2) * ((|t| : ℝ) : ℂ) ^ 2 / 4 + 1 := by unfold w; ring
      _ = _ := by
        unfold q
        rw [Complex.I_sq, ht2, root_sq, z, Complex.ofReal_pow]
        ring
  have hq : q * g = 1 := root_amp _
  have he : ((t : ℂ) ^ 2 * g - b) * (w + q) = -(b * g) := by
    calc
      _ = b * ((w ^ 2 - q ^ 2) * g + (w + q) * (q * g - 1)) := by
        rw [← hbw]
        ring
      _ = _ := by rw [hq, ← hw]; ring
  have hwre : w.re = |t| / 2 := by
    unfold w
    simp [div_eq_mul_inv]
  have hl : |t| / 2 ≤ ‖w + q‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    rw [Complex.add_re, hwre]
    exact le_add_of_nonneg_right (root_re _)
  change ‖(t : ℂ) ^ 2 * g - b‖ ≤ _
  apply le_of_mul_le_mul_right _ (half_pos (abs_pos.mpr ht))
  calc
    _ ≤ ‖(t : ℂ) ^ 2 * g - b‖ * ‖w + q‖ :=
      mul_le_mul_of_nonneg_left hl (norm_nonneg _)
    _ = ‖b‖ * ‖g‖ := by rw [← norm_mul, he, norm_neg, norm_mul]
    _ ≤ ‖b‖ := mul_le_of_le_one_right (norm_nonneg _) (amp_norm _)
    _ = _ := by
      unfold b
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (abs_nonneg _)]
      ring

private def absGauss (r t : ℝ) := |t| * Real.exp (-r * t ^ 2)

private theorem absGauss_integrable {r : ℝ} (hr : 0 < r) : Integrable (absGauss r) := by
  unfold absGauss
  simpa only [abs_mul, abs_of_pos (Real.exp_pos _)] using
    (integrable_mul_exp_neg_mul_sq hr).abs

private theorem absGauss_integral {r : ℝ} (hr : 0 < r) :
    (∫ t, absGauss r t) = r⁻¹ := by
  have hi : (∫ t : ℝ in Set.Ioi 0, t * Real.exp (-r * t ^ 2)) = (2 * r)⁻¹ := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg,
      Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_ofNat]
    exact integral_mul_cexp_neg_mul_sq (b := (r : ℂ)) hr
  have h := integral_comp_abs (f := fun t : ℝ ↦ t * Real.exp (-r * t ^ 2))
  simp only [sq_abs, hi] at h
  unfold absGauss
  rw [h]
  ring

theorem moment_one_error {r : ℝ} (hr : 0 < r) :
    ‖moment 1 r - (1 - I) * ((r⁻¹ : ℝ) : ℂ)‖ ≤
      2 * ‖1 - I‖ * Real.sqrt π / Real.sqrt r := by
  have hi : Integrable (fun t ↦ (absGauss r t : ℂ)) := (absGauss_integrable hr).ofReal
  have hb := (gauss_integrable 0 hr).const_mul (2 * ‖1 - I‖)
  have he : (∫ t, (2 * ‖1 - I‖) * gauss 0 r t) = 2 * ‖1 - I‖ * Real.sqrt π / Real.sqrt r := by
    rw [integral_const_mul, gauss_zero_integral hr, mul_div_assoc]
  rw [moment, ← absGauss_integral hr, ← integral_complex_ofReal,
    ← integral_const_mul, ← integral_sub (kernel_integrable 1 hr) (hi.const_mul (1 - I)), ← he]
  apply norm_integral_le_of_norm_le hb
  apply Eventually.of_forall
  intro t
  have h : kernel 1 r t - (1 - I) * (absGauss r t : ℂ) =
      ((t : ℂ) ^ 2 * amp (t ^ 2) - (1 - I) * (|t| : ℝ)) *
        (Real.exp (-r * t ^ 2) : ℂ) := by
    unfold kernel gauss absGauss
    push_cast
    ring
  rw [h, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  simp only [gauss, pow_zero, one_mul]
  exact mul_le_mul_of_nonneg_right (amp_tail t) (Real.exp_pos _).le

theorem moment_one_scaled :
    Tendsto (fun r : ℝ ↦ (r : ℂ) * moment 1 r) (𝓝[>] 0) (𝓝 (1 - I)) := by
  have h := scaled_bound_limit (K := 2 * ‖1 - I‖ * Real.sqrt π)
    (f := fun r ↦ moment 1 r - (1 - I) * ((r⁻¹ : ℝ) : ℂ)) (fun _ hr ↦ moment_one_error hr)
  have ht := h.add (tendsto_const_nhds (x := (1 - I)))
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hn := Complex.ofReal_ne_zero.mpr (show 0 < r from hr).ne'
  rw [Complex.ofReal_inv]
  field_simp
  ring

theorem beta_eq : beta = -1 + I := by
  have h0 := scaled_bound_limit (K := Real.sqrt π) (f := moment 0)
    (fun _ hr ↦ moment_zero_le hr)
  have hw : Tendsto wave (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h := (wave_hasDerivAt 0).continuousAt.continuousWithinAt
      (s := Set.Ioi (0 : ℝ))
    simpa [ContinuousWithinAt, wave] using h
  have hh := hw.mul ((h0.const_mul I).sub moment_one_scaled)
  rw [show (1 : ℂ) * (I * 0 - (1 - I)) = -1 + I by ring] at hh
  apply tendsto_nhds_unique flux_limit
  apply hh.congr'
  apply Eventually.of_forall
  intro r
  unfold flux rawD
  ring

end FPW.Hankel
