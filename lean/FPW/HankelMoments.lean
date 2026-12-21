import FPW.HankelKernel

/-!
# Integral identities for the outgoing radial solution

The two integrations by parts are on the full real axis. In each case both
the primitive and its derivative are integrable, so the boundary terms vanish.
-/

open MeasureTheory Filter Complex
open scoped Real Topology

noncomputable section
namespace FPW.Hankel

theorem gauss_zero_integral {r : ℝ} (_hr : 0 < r) :
    ∫ t, gauss 0 r t = Real.sqrt π / Real.sqrt r := by
  simp only [gauss, pow_zero, one_mul, integral_gaussian, Real.sqrt_div Real.pi_pos.le]

theorem gauss_one_integral {r : ℝ} (hr : 0 < r) :
    ∫ t, gauss 1 r t = (Real.sqrt π / Real.sqrt r) / (2 * r) := by
  have hd (t : ℝ) : HasDerivAt (fun x ↦ x * Real.exp (-r * x ^ 2))
      (gauss 0 r t - 2 * r * gauss 1 r t) t := by
    have h := hasDerivAt_id' t
    convert! h.mul (((h.pow 2).const_mul (-r)).exp) using 1
    simp only [gauss, Pi.pow_apply]
    ring
  have h0 := gauss_integrable 0 hr
  have h1 := (gauss_integrable 1 hr).const_mul (2 * r)
  have h := integral_eq_zero_of_hasDerivAt_of_integrable
    (f' := fun t ↦ gauss 0 r t - 2 * r * gauss 1 r t) hd
    (h0.sub h1) (integrable_mul_exp_neg_mul_sq hr)
  rw [integral_sub h0 h1, integral_const_mul, gauss_zero_integral hr] at h
  apply (eq_div_iff (by positivity : 2 * r ≠ 0)).mpr
  linarith only [h]

theorem moment_norm_le (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ‖moment n r‖ ≤ ∫ t, gauss n r t :=
  norm_integral_le_of_norm_le (gauss_integrable n hr) (Eventually.of_forall (kernel_norm n r))

theorem moment_zero_le {r : ℝ} (hr : 0 < r) :
    ‖moment 0 r‖ ≤ Real.sqrt π / Real.sqrt r :=
  (moment_norm_le 0 hr).trans_eq (gauss_zero_integral hr)

theorem moment_one_le {r : ℝ} (hr : 0 < r) :
    ‖moment 1 r‖ ≤ (Real.sqrt π / Real.sqrt r) / (2 * r) :=
  (moment_norm_le 1 hr).trans_eq (gauss_one_integral hr)

theorem moment_zero_error {r : ℝ} (hr : 0 < r) :
    ‖moment 0 r - ((Real.sqrt π / Real.sqrt r : ℝ) : ℂ)‖ ≤
      (Real.sqrt π / Real.sqrt r) / (8 * r) := by
  have h0 := gauss_integrable 0 hr
  have h1 := (gauss_integrable 1 hr).div_const 4
  have he : (∫ t, gauss 1 r t / 4) = (Real.sqrt π / Real.sqrt r) / (8 * r) := by
    rw [integral_div, gauss_one_integral hr]
    ring
  have h0c : Integrable (fun t ↦ (gauss 0 r t : ℂ)) := h0.ofReal
  rw [moment, ← gauss_zero_integral hr, ← integral_complex_ofReal, ← integral_sub
    (kernel_integrable 0 hr) h0c]
  apply le_trans _ (he.le.trans (by rw [gauss_zero_integral hr]))
  apply norm_integral_le_of_norm_le h1
  apply Eventually.of_forall
  intro t
  change ‖(gauss 0 r t : ℂ) * amp (t ^ 2) - (gauss 0 r t : ℂ)‖ ≤ _
  rw [← mul_sub_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (gauss_nonneg _ _ _)]
  apply (mul_le_mul_of_nonneg_left (amp_sub_one (t ^ 2) (sq_nonneg t))
    (gauss_nonneg 0 r t)).trans
  unfold gauss
  exact le_of_eq (by ring)

private def poly (n : ℕ) (r t : ℝ) : ℂ :=
  ((t ^ n * Real.exp (-r * t ^ 2) : ℝ) : ℂ) * amp (t ^ 2)

private theorem poly_integrable (n : ℕ) {r : ℝ} (hr : 0 < r) : Integrable (poly n r) := by
  have hi : Integrable (fun t : ℝ ↦ t ^ n * Real.exp (-r * t ^ 2)) := by
    simpa only [Real.rpow_natCast] using integrable_rpow_mul_exp_neg_mul_sq hr
      (show (-1 : ℝ) < (n : ℝ) by
        exact lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _))
  have hc : Continuous (poly n r) := by
    unfold poly
    exact Continuous.mul (by fun_prop) (continuous_amp.comp (continuous_id'.pow 2))
  apply hi.norm.mono' hc.aestronglyMeasurable
  apply Eventually.of_forall
  intro t
  rw [poly, norm_mul, Complex.norm_real]
  exact mul_le_of_le_one_right (norm_nonneg _) (amp_norm _)

private def primitive (r t : ℝ) : ℂ :=
  (t : ℂ) * (z (t ^ 2) * amp (t ^ 2)) * (Real.exp (-r * t ^ 2) : ℂ)

private theorem primitive_integrable {r : ℝ} (hr : 0 < r) : Integrable (primitive r) := by
  have he : primitive r = fun t ↦ poly 1 r t + I / 2 * poly 3 r t := by
    funext t
    unfold primitive poly z
    push_cast
    ring
  rw [he]
  exact (poly_integrable 1 hr).add ((poly_integrable 3 hr).const_mul (I / 2))

private theorem primitive_deriv (r t : ℝ) :
    HasDerivAt (primitive r) (kernel 0 r t + (I - 2 * r) * kernel 1 r t +
      (-I * r) * kernel 2 r t) t := by
  have ht := hasDerivAt_id' t
  have ha := (z_amp_hasDerivAt (t ^ 2)).scomp t (ht.pow 2)
  have he := (((ht.pow 2).const_mul (-r)).exp).ofReal_comp
  unfold primitive
  convert! (ht.ofReal_comp.mul ha).mul he using 1
  simp only [Function.comp_def, Pi.mul_apply, Pi.pow_apply, kernel, gauss,
    Complex.real_smul, z]
  push_cast
  ring

theorem moment_identity {r : ℝ} (hr : 0 < r) :
    moment 0 r + (I - 2 * r) * moment 1 r + (-I * r) * moment 2 r = 0 := by
  have h0 := kernel_integrable 0 hr
  have h1 := (kernel_integrable 1 hr).const_mul (I - 2 * r)
  have h2 := (kernel_integrable 2 hr).const_mul (-I * r)
  have h := integral_eq_zero_of_hasDerivAt_of_integrable
    (f' := fun t ↦ kernel 0 r t + (I - 2 * r) * kernel 1 r t +
      (-I * r) * kernel 2 r t) (primitive_deriv r)
    ((h0.add h1).add h2) (primitive_integrable hr)
  have h01 : Integrable (fun t ↦ kernel 0 r t + (I - 2 * r) * kernel 1 r t) :=
    h0.add h1
  rw [integral_add h01 h2, integral_add h0 h1, integral_const_mul,
    integral_const_mul] at h
  exact h

end FPW.Hankel
