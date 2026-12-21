import FPW.Prelude
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The real Bessel functions of orders zero and one

The two real angular moments use the normalized full circle.  All differentiation
under the integral is justified by a global bound of one.  Integration by parts
in the angular variable supplies the radial recurrence.
-/

noncomputable section

namespace FPW

open Filter MeasureTheory Topology
open scoped Real

/-- The real part of the zeroth circular Fourier coefficient. -/
def besselJ0 (x : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..2 * π, Real.cos (x * Real.cos t)) / (2 * π)

/-- The sine moment giving the real first-order Bessel function. -/
def besselJ1 (x : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..2 * π, Real.cos t * Real.sin (x * Real.cos t)) / (2 * π)

theorem besselJ0_zero : besselJ0 0 = 1 := by
  simp [besselJ0, intervalIntegral.integral_const, Real.pi_ne_zero]

theorem besselJ1_zero : besselJ1 0 = 0 := by
  simp [besselJ1]

private theorem abs_angular_mean_le {f : ℝ → ℝ} {C : ℝ} (h : ∀ t, |f t| ≤ C) :
    |(∫ t in (0 : ℝ)..2 * π, f t) / (2 * π)| ≤ C := by
  have hp : 0 < 2 * π := by positivity
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := 2 * π) (f := f) (C := C)
    (fun t _ => by simpa only [Real.norm_eq_abs] using h t)
  simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos hp] using hi

theorem abs_besselJ0_le_one (x : ℝ) : |besselJ0 x| ≤ 1 := by
  unfold besselJ0
  exact abs_angular_mean_le fun _ => Real.abs_cos_le_one _

theorem abs_besselJ1_le (x : ℝ) : |besselJ1 x| ≤ |x| := by
  unfold besselJ1
  apply abs_angular_mean_le
  intro t
  rw [abs_mul]
  calc
    _ ≤ |Real.sin (x * Real.cos t)| :=
      mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
    _ ≤ |x * Real.cos t| := Real.abs_sin_le_abs
    _ ≤ |x| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

theorem abs_besselJ0_sub_one_le (x : ℝ) : |besselJ0 x - 1| ≤ x ^ 2 := by
  have h : besselJ0 x - 1 =
      (∫ t in (0 : ℝ)..2 * π, Real.cos (x * Real.cos t) - 1) / (2 * π) := by
    have hc : Continuous (fun t => Real.cos (x * Real.cos t)) := by fun_prop
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, mul_one, sub_div, div_self (by positivity)]
    rfl
  rw [h]
  apply abs_angular_mean_le
  intro t
  have hcos : Real.cos t ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.sin t)]
  have hm := mul_le_mul_of_nonneg_left hcos (sq_nonneg x)
  have ht := Real.one_sub_sq_div_two_le_cos (x := x * Real.cos t)
  rw [mul_pow] at ht
  apply abs_le.mpr
  constructor
  · linarith [sq_nonneg x]
  · linarith [Real.cos_le_one (x * Real.cos t), sq_nonneg x]

private theorem hasDerivAt_angular_integral (F G : ℝ → ℝ → ℝ)
    (hF : ∀ x, Continuous (F x)) (hG : ∀ x, Continuous (G x))
    (hbound : ∀ x t, |G x t| ≤ 1)
    (hd : ∀ x t, HasDerivAt (fun u => F u t) (G x t) x) (x : ℝ) :
    HasDerivAt (fun u => ∫ t in (0 : ℝ)..2 * π, F u t)
      (∫ t in (0 : ℝ)..2 * π, G x t) x := by
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (bound := fun _ => (1 : ℝ)) (s := Set.univ)
    (Filter.univ_mem : Set.univ ∈ 𝓝 x)
    (.of_forall fun u => (hF u).aestronglyMeasurable)
    ((hF x).intervalIntegrable _ _) (hG x).aestronglyMeasurable
    (.of_forall fun t _ u _ => by simpa only [Real.norm_eq_abs] using hbound u t)
    (continuous_const.intervalIntegrable _ _) (.of_forall fun t _ u _ => hd u t)).2

theorem hasDerivAt_besselJ0 (x : ℝ) : HasDerivAt besselJ0 (-besselJ1 x) x := by
  have h := hasDerivAt_angular_integral
    (fun u t => Real.cos (u * Real.cos t))
    (fun u t => -(Real.cos t * Real.sin (u * Real.cos t)))
    (by intro u; fun_prop) (by intro u; fun_prop)
    (fun u t => by
      rw [abs_neg, abs_mul]
      exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_sin_le_one _))
    (fun u t => by
      convert ((hasDerivAt_id' u).mul_const (Real.cos t)).cos using 1
      ring) x
  unfold besselJ0 besselJ1
  simpa only [intervalIntegral.integral_neg, neg_div] using h.div_const (2 * π)

/-- Moment formula for the first derivative, also valid at the origin. -/
theorem hasDerivAt_besselJ1_integral (x : ℝ) :
    HasDerivAt besselJ1
      ((∫ t in (0 : ℝ)..2 * π, Real.cos t ^ 2 * Real.cos (x * Real.cos t)) / (2 * π)) x := by
  exact (hasDerivAt_angular_integral
    (fun u t => Real.cos t * Real.sin (u * Real.cos t))
    (fun u t => Real.cos t ^ 2 * Real.cos (u * Real.cos t))
    (by intro u; fun_prop) (by intro u; fun_prop)
    (fun u t => by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      have h : Real.cos t ^ 2 ≤ 1 := by
        nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.sin t)]
      exact mul_le_one₀ h (abs_nonneg _) (Real.abs_cos_le_one _))
    (fun u t => by
      refine ((((hasDerivAt_id' u).mul_const (Real.cos t)).sin).const_mul (Real.cos t)).congr_deriv ?_
      ring) x).div_const (2 * π)

theorem continuous_besselJ0 : Continuous besselJ0 :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_besselJ0 x).continuousAt

theorem continuous_besselJ1 : Continuous besselJ1 :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_besselJ1_integral x).continuousAt

theorem deriv_besselJ0 (x : ℝ) : deriv besselJ0 x = -besselJ1 x :=
  (hasDerivAt_besselJ0 x).deriv

theorem deriv_besselJ1_zero : deriv besselJ1 0 = 1 / 2 := by
  rw [(hasDerivAt_besselJ1_integral 0).deriv]
  simp only [zero_mul, Real.cos_zero, mul_one, integral_cos_sq, Real.sin_zero,
    Real.sin_two_pi, mul_zero, sub_zero, zero_add]
  field_simp

private theorem besselJ1_recurrence_raw (x : ℝ) :
    besselJ1 x = x * (besselJ0 x - deriv besselJ1 x) := by
  let f₀ := fun t => Real.cos (x * Real.cos t)
  let f₁ := fun t => Real.cos t * Real.sin (x * Real.cos t)
  let f₂ := fun t => Real.cos t ^ 2 * Real.cos (x * Real.cos t)
  have h₀ : Continuous f₀ := by unfold f₀; fun_prop
  have h₁ : Continuous f₁ := by unfold f₁; fun_prop
  have h₂ : Continuous f₂ := by unfold f₂; fun_prop
  have hd : ∀ t : ℝ,
      HasDerivAt (fun u => Real.sin u * Real.sin (x * Real.cos u))
        (f₁ t - x * (f₀ t - f₂ t)) t := by
    intro t
    refine ((Real.hasDerivAt_sin t).mul (((Real.hasDerivAt_cos t).const_mul x).sin)).congr_deriv ?_
    unfold f₀ f₁ f₂
    linear_combination -x * Real.cos (x * Real.cos t) * (Real.sin_sq_add_cos_sq t)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := 2 * π) (f' := fun t => f₁ t - x * (f₀ t - f₂ t)) (fun t _ => hd t)
    ((h₁.sub (continuous_const.mul (h₀.sub h₂))).intervalIntegrable _ _)
  have hsub : Continuous (fun t => x * (f₀ t - f₂ t)) := continuous_const.mul (h₀.sub h₂)
  rw [intervalIntegral.integral_sub (h₁.intervalIntegrable _ _)
        (hsub.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (h₀.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
      Real.sin_two_pi, Real.sin_zero, zero_mul, zero_mul, sub_zero] at hi
  rw [(hasDerivAt_besselJ1_integral x).deriv]
  change (∫ t in (0 : ℝ)..2 * π, f₁ t) / (2 * π) =
    x * ((∫ t in (0 : ℝ)..2 * π, f₀ t) / (2 * π) -
      (∫ t in (0 : ℝ)..2 * π, f₂ t) / (2 * π))
  rw [← sub_div, ← mul_div_assoc, sub_eq_zero.mp hi]

theorem hasDerivAt_besselJ1 {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt besselJ1 (besselJ0 x - besselJ1 x / x) x := by
  have h : deriv besselJ1 x = besselJ0 x - besselJ1 x / x := by
    rw [besselJ1_recurrence_raw x, mul_div_cancel_left₀ _ hx]
    ring
  rw [← h]
  exact (hasDerivAt_besselJ1_integral x).differentiableAt.hasDerivAt

theorem deriv_besselJ1 {x : ℝ} (hx : x ≠ 0) :
    deriv besselJ1 x = besselJ0 x - besselJ1 x / x :=
  (hasDerivAt_besselJ1 hx).deriv

theorem besselJ0_ode {x : ℝ} (hx : x ≠ 0) :
    deriv (deriv besselJ0) x + deriv besselJ0 x / x + besselJ0 x = 0 := by
  have hd : deriv besselJ0 = -besselJ1 := funext deriv_besselJ0
  rw [hd, (hasDerivAt_besselJ1 hx).neg.deriv]
  simp only [Pi.neg_apply]
  ring

theorem besselJ1_ode {x : ℝ} (hx : x ≠ 0) :
    deriv (deriv besselJ1) x + deriv besselJ1 x / x + (1 - 1 / x ^ 2) * besselJ1 x = 0 := by
  have he : deriv besselJ1 =ᶠ[𝓝 x] (fun y => besselJ0 y - besselJ1 y / y) := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact deriv_besselJ1 hy
  have hd := (hasDerivAt_besselJ0 x).sub ((hasDerivAt_besselJ1 hx).div (hasDerivAt_id' x) hx)
  rw [(hd.congr_of_eventuallyEq he).deriv, deriv_besselJ1 hx]
  field_simp
  ring

end FPW
