import FPW.BesselJ
import FPW.Oscillation
import FPW.PlaneWave
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The zeroth and first Jacobi–Anger coefficients

Reflection and translation of a full circle reduce the complex plane-wave
averages to the real moments from BesselJ.  The resulting formula includes the
origin, where the polar expression is interpreted as zero.
-/

noncomputable section

namespace FPW

open Filter MeasureTheory Topology
open scoped Real

def besselV0 (X : ℂ) : ℂ := (besselJ1 ‖X‖ : ℂ) * X / (‖X‖ : ℂ)

@[simp] theorem besselV0_zero : besselV0 0 = 0 := by simp [besselV0]

theorem besselV0_polar (X : ℂ) :
    besselV0 X = (besselJ1 ‖X‖ : ℂ) * oscExp (Complex.arg X) := by
  by_cases h : X = 0
  · simp [h, besselJ1_zero]
  have hn : (‖X‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
  have ha : (‖X‖ : ℂ) * oscExp (Complex.arg X) = X := Complex.norm_mul_exp_arg_mul_I X
  rw [besselV0, div_eq_iff hn, mul_assoc, mul_comm (oscExp (Complex.arg X)), ha]

private def bjCirc (f : ℝ → ℂ) : ℂ := ∫ t in (0 : ℝ)..2 * π, f t

private theorem bjCirc_shift {f : ℝ → ℂ} (hp : Function.Periodic f (2 * π)) (s : ℝ) :
    bjCirc (fun t => f (t + s)) = bjCirc f := by
  unfold bjCirc
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (2 * π) s]
  simpa only [zero_add] using hp.intervalIntegral_add_eq s 0

private theorem bjCirc_pair {f g h : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hs : bjCirc g = bjCirc f) (hp : ∀ t, f t + g t = 2 * h t) :
    bjCirc f = bjCirc h := by
  apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
  calc
    _ = bjCirc f + bjCirc g := by rw [hs, two_mul]
    _ = bjCirc (fun t => f t + g t) :=
      (intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)).symm
    _ = _ := by
      rw [funext hp]
      exact intervalIntegral.integral_const_mul (2 : ℂ) h

private theorem bj_osc_real (t : ℝ) :
    oscExp t = (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
  rw [oscExp, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

private theorem bj_osc_star (t : ℝ) : star (oscExp t) = oscExp (-t) := by
  rw [Complex.star_def, bj_osc_real, bj_osc_real, map_add, map_mul, Complex.conj_ofReal,
    Complex.conj_ofReal, Complex.conj_I, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg,
    mul_neg, neg_mul]

private theorem bj_plane_shift (t s r : ℝ) :
    planeWave 1 (-oscExp (t + s)) ((r : ℂ) * oscExp s) = oscExp (-(r * Real.cos t)) := by
  have hi : oscExp (-s) * oscExp s = 1 := by
    rw [← oscExp_add, neg_add_cancel]
    simp [oscExp]
  have he : star (-oscExp (t + s)) * ((r : ℂ) * oscExp s) = -(r : ℂ) * oscExp (-t) := by
    rw [star_neg, bj_osc_star, show -(t + s) = -t + -s by ring, oscExp_add]
    calc
      _ = (-(r : ℂ) * oscExp (-t)) * (oscExp (-s) * oscExp s) := by ring
      _ = _ := by rw [hi, mul_one]
  have hr : (-(r : ℂ) * oscExp (-t)).re = -(r * Real.cos t) := by
    rw [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      oscExp, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    ring
  rw [planeWave, he, hr, one_mul, oscExp, mul_comm Complex.I]

private def bjAxial (r t : ℝ) : ℂ := oscExp (-(r * Real.cos t))

private theorem bjAxial_zero (r : ℝ) :
    bjCirc (bjAxial r) = ((∫ t in (0 : ℝ)..2 * π, Real.cos (r * Real.cos t) : ℝ) : ℂ) := by
  have hp : Function.Periodic (bjAxial r) (2 * π) := by
    intro t
    simp [bjAxial]
  rw [← intervalIntegral.integral_ofReal]
  apply bjCirc_pair (g := fun t => bjAxial r (t + π)) (h := fun t => ↑(Real.cos (r * Real.cos t)))
    (by unfold bjAxial oscExp; fun_prop) (by unfold bjAxial oscExp; fun_prop) (bjCirc_shift hp π)
  intro t
  simp only [bjAxial, bj_osc_real, Real.cos_add_pi, mul_neg, neg_neg, Real.cos_neg,
    Real.sin_neg, Complex.ofReal_neg]
  ring

private theorem bjAxial_one (r : ℝ) :
    bjCirc (fun t => oscExp t * bjAxial r t) =
      -Complex.I * ((∫ t in (0 : ℝ)..2 * π, Real.cos t * Real.sin (r * Real.cos t) : ℝ) : ℂ) := by
  let f := fun t => oscExp t * bjAxial r t
  let g := fun t => (Real.cos t : ℂ) * bjAxial r t
  have hf : Continuous f := by unfold f bjAxial oscExp; fun_prop
  have hg : Continuous g := by unfold g bjAxial oscExp; fun_prop
  have hr : bjCirc (fun t => f (2 * π - t)) = bjCirc f := by
    unfold bjCirc
    rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
  have hfg : bjCirc f = bjCirc g := by
    apply bjCirc_pair hf (hf.comp (continuous_const.sub continuous_id)) hr
    intro t
    simp only [f, g, bjAxial, bj_osc_real, Function.comp_apply, id_eq, Real.cos_two_pi_sub,
      Real.sin_two_pi_sub, Complex.ofReal_neg]
    ring
  have hp : Function.Periodic g (2 * π) := by
    intro t
    simp only [g, bjAxial, Real.cos_add_two_pi]
  change bjCirc f = _
  rw [hfg, ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
  apply bjCirc_pair hg (g := fun t => g (t + π))
    (h := fun t => -Complex.I * ((Real.cos t * Real.sin (r * Real.cos t) : ℝ) : ℂ))
    (hg.comp (continuous_id.add continuous_const)) (bjCirc_shift hp π)
  intro t
  simp only [g, bjAxial, bj_osc_real, Real.cos_add_pi, mul_neg, neg_neg, Real.cos_neg,
    Real.sin_neg, Complex.ofReal_neg, Complex.ofReal_mul]
  ring

private theorem bjWave_shift (X : ℂ) :
    bjCirc (fun t => oscExp t * planeWave 1 (-oscExp t) X) =
      oscExp (Complex.arg X) * bjCirc (fun t => oscExp t * bjAxial ‖X‖ t) := by
  let f := fun t => oscExp t * planeWave 1 (-oscExp t) X
  have hp : Function.Periodic f (2 * π) := by
    intro t
    simp only [f, oscExp_add_period]
  have he : (fun t => f (t + Complex.arg X)) =
      fun t => oscExp (Complex.arg X) * (oscExp t * bjAxial ‖X‖ t) := by
    funext t
    have hh := bj_plane_shift t (Complex.arg X) ‖X‖
    rw [show (‖X‖ : ℂ) * oscExp (Complex.arg X) = X from Complex.norm_mul_exp_arg_mul_I X] at hh
    unfold f bjAxial
    rw [hh, oscExp_add]
    ring
  change bjCirc f = _
  rw [← bjCirc_shift hp (Complex.arg X), he]
  exact intervalIntegral.integral_const_mul _ _

theorem besselJ0_jacobi (X : ℂ) :
    (∫ t in (0 : ℝ)..2 * π, planeWave 1 (-oscExp t) X) / ((2 * π : ℝ) : ℂ) =
      (besselJ0 ‖X‖ : ℂ) := by
  let f := fun t => planeWave 1 (-oscExp t) X
  have hp : Function.Periodic f (2 * π) := by
    intro t
    simp only [f, oscExp_add_period]
  have he : (fun t => f (t + Complex.arg X)) = bjAxial ‖X‖ := by
    funext t
    have hh := bj_plane_shift t (Complex.arg X) ‖X‖
    rw [show (‖X‖ : ℂ) * oscExp (Complex.arg X) = X from Complex.norm_mul_exp_arg_mul_I X] at hh
    exact hh
  change bjCirc f / _ = _
  rw [← bjCirc_shift hp (Complex.arg X), he, bjAxial_zero, besselJ0, Complex.ofReal_div]

theorem besselV0_jacobi (X : ℂ) :
    (∫ t in (0 : ℝ)..2 * π, oscExp t * planeWave 1 (-oscExp t) X) / ((2 * π : ℝ) : ℂ) =
      (-Complex.I) * besselV0 X := by
  change bjCirc (fun t => oscExp t * planeWave 1 (-oscExp t) X) / _ = _
  rw [bjWave_shift, bjAxial_one, besselV0_polar, besselJ1, Complex.ofReal_div]
  ring

end FPW
