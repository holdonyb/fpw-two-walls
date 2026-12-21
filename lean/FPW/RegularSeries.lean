import FPW.RegularDecay
import Mathlib.Analysis.Fourier.AddCircle

/-!
# Reconstruction on every interior circle

The interval averages coincide with the usual Fourier coefficients for
probability Haar measure. The geometric estimate gives absolute convergence,
including at the origin. A weighted version records the angular bandwidth.
-/

noncomputable section

namespace FPW.RegularFourier

open Set Metric
open scoped Real

local instance : Fact (0 < (2 : ℝ) * π) := ⟨by positivity⟩

variable {v : ℂ → ℂ} {R r b B : ℝ}

theorem fourier_osc (n : ℤ) (t : ℝ) :
    fourier n (t : AddCircle (2 * π)) = oscExp ((n : ℝ) * t) := by
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [fourier_coe_apply, oscExp]
  congr 1
  push_cast
  field_simp

def circleTrace (v : ℂ → ℂ) (r : ℝ) (θ : AddCircle (2 * π)) : ℂ :=
  v ((r : ℂ) * fourier 1 θ)

theorem circleTrace_real (v : ℂ → ℂ) (r t : ℝ) :
    circleTrace v r (t : AddCircle (2 * π)) = trace v r t := by
  rw [circleTrace, fourier_osc, Int.cast_one, one_mul]
  rfl

theorem continuous_circleTrace (hv : Helmholtz 1 v (ball 0 R)) (hr : |r| < R) :
    Continuous (circleTrace v r) := by
  apply hv.1.continuousOn.comp_continuous (continuous_const.mul (fourier 1).continuous)
  intro θ
  rw [mem_ball, dist_zero_right, Pi.mul_apply, norm_mul, fourier_apply, Circle.norm_coe, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  exact hr

theorem coeff_eq_fourierCoeff (v : ℂ → ℂ) (n : ℤ) (r : ℝ) :
    coeff v n r = fourierCoeff (circleTrace v r) n := by
  rw [coeff, mean, fourierCoeff_eq_intervalIntegral _ _ 0, zero_add, Complex.real_smul,
    one_div, Complex.ofReal_inv, div_eq_mul_inv, mul_comm]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [smul_eq_mul, fourier_osc, Int.cast_neg, circleTrace_real]
  rfl

private theorem geometric_int {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    Summable (fun n : ℤ => q ^ n.natAbs) := by
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor <;> simpa only [Int.natAbs_neg, Int.natAbs_natCast] using
    (summable_geometric_of_lt_one hq hq')

theorem coeff_summable_weighted (hv : Helmholtz 1 v (ball 0 R))
    (hr : r ∈ Ico 0 b) (hbR : b < R) {δ : ℝ} (hδ : r / b * Real.exp δ < 1) :
    Summable (fun n : ℤ => ‖coeff v n r‖ * Real.exp ((n.natAbs : ℝ) * δ)) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) b).exists_bound_of_continuousOn
    (hv.1.continuousOn.mono (closedBall_subset_ball hbR))
  have hb := hr.1.trans_lt hr.2
  have hq := mul_nonneg (div_nonneg hr.1 hb.le) (Real.exp_pos δ).le
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _
    ((geometric_int hq hδ).mul_left (evalConstant b * C))
  intro n
  rw [Real.exp_nat_mul, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (coeff_decay hv n hb hbR hC ⟨hr.1, hr.2.trans hbR⟩) (by positivity)

theorem coeff_summable (hv : Helmholtz 1 v (ball 0 R)) (hr : r ∈ Ico 0 R) :
    Summable (fun n : ℤ => coeff v n r) := by
  obtain ⟨b, hrb, hbR⟩ := exists_between hr.2
  have h : r / b * Real.exp 0 < 1 := by
    rw [Real.exp_zero, mul_one]
    exact (div_lt_one (hr.1.trans_lt hrb)).mpr hrb
  apply Summable.of_norm
  simpa only [mul_zero, Real.exp_zero, mul_one] using
    coeff_summable_weighted hv ⟨hr.1, hrb⟩ hbR h

theorem hasSum_coeff (hv : Helmholtz 1 v (ball 0 R)) (hr : r ∈ Ico 0 R) (t : ℝ) :
    HasSum (fun n : ℤ => coeff v n r * oscExp ((n : ℝ) * t)) (trace v r t) := by
  have hc := continuous_circleTrace hv (r := r) (by rw [abs_of_nonneg hr.1]; exact hr.2)
  let f : C(AddCircle (2 * π), ℂ) := ⟨circleTrace v r, hc⟩
  have hs : Summable (fourierCoeff f) :=
    (coeff_summable hv hr).congr fun n => coeff_eq_fourierCoeff v n r
  have he := has_pointwise_sum_fourier_series_of_summable hs (t : AddCircle (2 * π))
  change HasSum (fun n : ℤ => fourierCoeff (circleTrace v r) n •
    fourier n (t : AddCircle (2 * π))) (circleTrace v r (t : AddCircle (2 * π))) at he
  simpa only [← coeff_eq_fourierCoeff, smul_eq_mul, fourier_osc, circleTrace_real] using he

theorem hasSum_besselJ (hv : Helmholtz 1 v (ball 0 R)) (hr : r ∈ Ico 0 R) (t : ℝ) :
    HasSum (fun n : ℤ => scalar v R n * (besselJ n.natAbs r : ℂ) * oscExp ((n : ℝ) * t))
      (v ((r : ℂ) * oscExp t)) := by
  simpa only [coeff_eq_besselJ_nonneg hv _ hr, trace, point] using hasSum_coeff hv hr t

end FPW.RegularFourier
