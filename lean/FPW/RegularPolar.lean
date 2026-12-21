import FPW.RegularRadial

/-!
# Real polar form of the equation and the radial ODE

The Cartesian Hessian is only evaluated in real directions.  The trace is
invariant under the real rotation to the radial and angular unit vectors.
Two angular integrations by parts produce n² with no boundary terms.
-/

noncomputable section

namespace FPW.RegularFourier

open MeasureTheory Metric
open scoped Real

def tangent (t : ℝ) : ℂ := Complex.I * oscExp t

def angular (v : ℂ → ℂ) (r t : ℝ) : ℂ :=
  (r : ℂ) * fderiv ℝ v (point r t) (tangent t)

def angular₂ (v : ℂ → ℂ) (r t : ℝ) : ℂ :=
  (-(r : ℂ) ^ 2) * (trace v r t + radial₂ v r t) + (-(r : ℂ)) * radial v r t

theorem phase_deriv (t : ℝ) : HasDerivAt oscExp (tangent t) t := by
  refine (((hasDerivAt_id' t).ofReal_comp.mul_const Complex.I).cexp).congr_deriv ?_
  unfold tangent oscExp
  rw [Complex.ofReal_one, one_mul, mul_comm]

theorem tangent_deriv (t : ℝ) : HasDerivAt tangent (-oscExp t) t := by
  refine ((phase_deriv t).const_mul Complex.I).congr_deriv ?_
  rw [tangent, ← mul_assoc, Complex.I_mul_I, neg_one_mul]

theorem point_angular_deriv (r t : ℝ) : HasDerivAt (point r) (r • tangent t) t := by
  rw [Complex.real_smul]
  exact (phase_deriv t).const_mul (r : ℂ)

theorem weight_deriv (n : ℤ) (t : ℝ) :
    HasDerivAt (weight n) (-(Complex.I * (n : ℂ)) * weight n t) t := by
  refine (((((hasDerivAt_id' t).const_mul (-(n : ℝ))).ofReal_comp).mul_const
    Complex.I).cexp).congr_deriv ?_
  unfold weight oscExp
  simp only [mul_one, Complex.ofReal_neg, Complex.ofReal_intCast]
  ring

theorem weight_endpoints (n : ℤ) : weight n (2 * π) = weight n 0 := by
  have h := Complex.exp_int_mul_two_pi_mul_I (-n)
  rw [Int.cast_neg] at h
  simp only [weight, oscExp, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_intCast,
    Complex.ofReal_ofNat, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  rw [mul_assoc, h]

theorem mean_deriv (n : ℤ) {f g : ℝ → ℂ} (h : ∀ t, HasDerivAt f (g t) t)
    (hg : Continuous g) (hf : f (2 * π) = f 0) :
    mean n g = Complex.I * (n : ℂ) * mean n f := by
  have hc : Continuous (fun t => -(Complex.I * (n : ℂ)) * weight n t) :=
    continuous_const.mul (continuous_weight n)
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := 0) (b := 2 * π) (u := weight n) (v := f)
    (u' := fun t => -(Complex.I * (n : ℂ)) * weight n t) (v' := g)
    (fun t _ => weight_deriv n t) (fun t _ => h t) (hc.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _)
  rw [weight_endpoints, hf, sub_self] at hi
  simp_rw [mul_assoc (-(Complex.I * (n : ℂ))) (weight n _) _] at hi
  rw [intervalIntegral.integral_const_mul] at hi
  rw [mean, mean, hi]
  ring

theorem mean_add (n : ℤ) {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    mean n (fun t => f t + g t) = mean n f + mean n g := by
  unfold mean
  have h₁ : Continuous (fun t => weight n t * f t) := (continuous_weight n).mul hf
  have h₂ : Continuous (fun t => weight n t * g t) := (continuous_weight n).mul hg
  simp_rw [mul_add]
  rw [intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _), add_div]

theorem mean_mul (n : ℤ) (c : ℂ) (f : ℝ → ℂ) :
    mean n (fun t => c * f t) = c * mean n f := by
  unfold mean
  simp_rw [mul_left_comm (weight n _) c _]
  rw [intervalIntegral.integral_const_mul, mul_div_assoc]

private theorem oscExp_real (t : ℝ) :
    oscExp t = Real.cos t • (1 : ℂ) + Real.sin t • Complex.I := by
  rw [oscExp, Complex.exp_mul_I, Complex.real_smul, Complex.real_smul, mul_one,
    Complex.ofReal_cos, Complex.ofReal_sin]

private theorem tangent_real (t : ℝ) :
    tangent t = (-Real.sin t) • (1 : ℂ) + Real.cos t • Complex.I := by
  rw [tangent, oscExp_real, Complex.real_smul, Complex.real_smul, Complex.real_smul,
    Complex.real_smul, Complex.ofReal_neg, mul_add, mul_left_comm Complex.I _ Complex.I,
    Complex.I_mul_I]
  ring

theorem hessian_trace_rotation (L : ℂ →L[ℝ] ℂ →L[ℝ] ℂ) (t : ℝ) :
    L (oscExp t) (oscExp t) + L (tangent t) (tangent t) =
      L 1 1 + L Complex.I Complex.I := by
  have h := congrArg Complex.ofReal (Real.sin_sq_add_cos_sq t)
  rw [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_one] at h
  rw [oscExp_real, tangent_real]
  simp only [map_add, map_smul, add_apply, smul_apply]
  simp only [Complex.real_smul, Complex.ofReal_neg]
  linear_combination (L 1 1 + L Complex.I Complex.I) * h

variable {v : ℂ → ℂ} {R r : ℝ}

theorem second_eq_hess (hv : Helmholtz 1 v (ball 0 R)) {X : ℂ} (hX : X ∈ ball (0 : ℂ) R)
    (e : ℂ) : second v e X = fderiv ℝ (fderiv ℝ v) X e e := by
  have h := (hasDD hv hX).clm_apply (hasFDerivAt_const e X)
  unfold second
  rw [h.fderiv]
  simp

theorem continuous_angular (hv : Helmholtz 1 v (ball 0 R)) (hr : |r| < R) :
    Continuous (angular v r) := by
  have ht : Continuous tangent := by unfold tangent oscExp; fun_prop
  exact continuous_const.mul ((point_continuousOn (contDiffOn_fderiv hv).continuousOn hr).clm_apply ht)

theorem continuous_angular₂ (hv : Helmholtz 1 v (ball 0 R)) (hr : |r| < R) :
    Continuous (angular₂ v r) :=
  (continuous_const.mul ((continuous_trace hv hr).add (continuous_radial₂ hv hr))).add
    (continuous_const.mul (continuous_radial hv hr))

theorem trace_angular_deriv (hv : Helmholtz 1 v (ball 0 R)) (hr : |r| < R) (t : ℝ) :
    HasDerivAt (trace v r) (angular v r t) t := by
  refine ((hasD hv (point_mem hr t)).comp_hasDerivAt t (point_angular_deriv r t)).congr_deriv ?_
  rw [map_smul, Complex.real_smul]
  rfl

theorem angular_deriv (hv : Helmholtz 1 v (ball 0 R)) (hr : |r| < R) (t : ℝ) :
    HasDerivAt (angular v r) (angular₂ v r t) t := by
  have hX := point_mem hr t
  have h := (hasDD hv hX).comp_hasDerivAt t (point_angular_deriv r t)
  refine ((h.clm_apply (tangent_deriv t)).const_mul (r : ℂ)).congr_deriv ?_
  have hH := hv.2 (point r t) hX
  rw [Complex.ofReal_one, one_pow, one_mul, second_eq_hess hv hX, second_eq_hess hv hX,
    ← hessian_trace_rotation _ t] at hH
  unfold angular₂ trace radial₂ radial
  simp only [Function.comp_apply, map_smul, smul_apply, map_neg]
  simp only [Complex.real_smul]
  linear_combination (r : ℂ) ^ 2 * hH

theorem coeff_ode (hv : Helmholtz 1 v (ball 0 R)) (n : ℤ) (hr : |r| < R) :
    (r : ℂ) ^ 2 * coeffDD v n r + (r : ℂ) * coeffD v n r +
      ((r : ℂ) ^ 2 - (n : ℂ) ^ 2) * coeff v n r = 0 := by
  have hper : oscExp (2 * π) = oscExp 0 := by
    simpa only [zero_add] using oscExp_add_period 0
  have h₁ := mean_deriv n (trace_angular_deriv hv hr) (continuous_angular hv hr)
    (by unfold trace point; rw [hper])
  have h₂ := mean_deriv n (angular_deriv hv hr) (continuous_angular₂ hv hr)
    (by unfold angular point tangent; rw [hper])
  have hc : Continuous (fun t => -(r : ℂ) ^ 2 * (trace v r t + radial₂ v r t)) :=
    continuous_const.mul ((continuous_trace hv hr).add (continuous_radial₂ hv hr))
  have hd : Continuous (fun t => -(r : ℂ) * radial v r t) :=
    continuous_const.mul (continuous_radial hv hr)
  unfold angular₂ at h₂
  rw [mean_add n hc hd, mean_mul, mean_mul, mean_add n (continuous_trace hv hr)
    (continuous_radial₂ hv hr), h₁, ← mul_assoc, mul_mul_mul_comm, Complex.I_mul_I] at h₂
  unfold coeffDD coeffD coeff
  linear_combination -h₂

end FPW.RegularFourier
