import FPW.RegularWave
import FPW.RegularShift
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Directional derivatives of the bilateral system

The two shifts are valid for every integer order. All estimates refer to
closed circles strictly inside the input ball.
-/

noncomputable section

namespace FPW.RegularInput

open Set Metric MeasureTheory
open scoped Real

def lowerFactor (e : ℂ) : ℂ := -Complex.I / 2 * e
def upperFactor (e : ℂ) : ℂ := -Complex.I / 2 * star e

private theorem phase_split (t e' : ℂ) :
    planePhase 1 (-t) e' = lowerFactor e' * star t + upperFactor e' * t := by
  have h : (star t * e') + star (star t * e') = ((2 * (star t * e').re : ℝ) : ℂ) :=
    Complex.add_conj _
  rw [star_mul, star_star, Complex.ofReal_mul, Complex.ofReal_ofNat] at h
  rw [planePhase_apply, one_mul, star_neg, neg_mul, Complex.neg_re, Complex.ofReal_neg,
    lowerFactor, upperFactor]
  linear_combination (Complex.I / 2) * h

private theorem weighted_phase (n : ℤ) (t : ℝ) (e : ℂ) :
    angular n t * planePhase 1 (-oscExp t) e =
      lowerFactor e * angular (n - 1) t + upperFactor e * angular (n + 1) t := by
  have h₁ : angular (-1) t = star (oscExp t) := by rw [angular, osc_star]; simp
  have h₂ : angular 1 t = oscExp t := by simp [angular]
  rw [phase_split, sub_eq_add_neg, angular_mul n (-1), angular_mul n 1, h₁, h₂]
  ring

theorem angular_differentiable (n : ℤ) :
    Differentiable ℝ (waveAngularIntegral (angular n)) :=
  (waveAngularIntegral_contDiff (continuous_angular n) 1).differentiable (by simp)

theorem wave_differentiable (n : ℤ) : Differentiable ℝ (wave n) := by
  have h : wave n = fun y =>
      ((2 * π : ℝ) : ℂ)⁻¹ * waveAngularIntegral (angular n) y := by
    funext y
    rw [wave, inv_mul_eq_div]
  rw [h]
  intro x
  exact ((angular_differentiable n x).hasFDerivAt.const_mul _).differentiableAt

theorem wave_fderiv_apply (n : ℤ) (x e : ℂ) :
    fderiv ℝ (wave n) x e =
      lowerFactor e * wave (n - 1) x + upperFactor e * wave (n + 1) x := by
  have h : wave n = fun y =>
      ((2 * π : ℝ) : ℂ)⁻¹ * waveAngularIntegral (angular n) y := by
    funext y
    rw [wave, inv_mul_eq_div]
  rw [h, fderiv_const_mul (angular_differentiable n x), smul_apply, smul_eq_mul,
    waveAngularIntegral_fderiv_apply (continuous_angular n)]
  have hc (k : ℤ) (a : ℂ) :
      Continuous (fun t => a * (angular k t * planeWave 1 (-oscExp t) x)) :=
    continuous_const.mul ((continuous_angular k).mul (by unfold planeWave oscExp; fun_prop))
  unfold wave waveAngularIntegral
  simp_rw [weighted_phase, add_mul, mul_assoc (lowerFactor e), mul_assoc (upperFactor e)]
  rw [intervalIntegral.integral_add ((hc _ _).intervalIntegrable _ _)
      ((hc _ _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

theorem wave_norm_bound (n : ℤ) {x : ℂ} {b : ℝ} (hx : ‖x‖ ≤ b) :
    ‖wave n x‖ ≤ besselLeading n.natAbs b :=
  (wave_norm_le n x).trans (leading_mono _ (norm_nonneg _) hx)

theorem wave_fderiv_norm_bound (n : ℤ) {x : ℂ} {b : ℝ} (hx : ‖x‖ ≤ b) :
    ‖fderiv ℝ (wave n) x‖ ≤
      besselLeading (n - 1).natAbs b + besselLeading (n + 1).natAbs b := by
  have hb := (norm_nonneg x).trans hx
  have hl := RegularFourier.leading_nonneg (n - 1).natAbs hb
  have hu := RegularFourier.leading_nonneg (n + 1).natAbs hb
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg hl hu)
  intro e
  rw [wave_fderiv_apply, add_mul, mul_comm _ ‖e‖, mul_comm (besselLeading _ _) ‖e‖]
  have hh : ‖-Complex.I / 2‖ ≤ 1 := by norm_num
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, lowerFactor, norm_mul]
    exact mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) hh)
      (wave_norm_bound _ hx) (norm_nonneg _) (norm_nonneg _)
  · rw [norm_mul, upperFactor, norm_mul, norm_star]
    exact mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) hh)
      (wave_norm_bound _ hx) (norm_nonneg _) (norm_nonneg _)

end FPW.RegularInput
