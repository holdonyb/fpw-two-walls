import FPW.BesselOrders
import FPW.BesselRegular

/-!
# Jacobi–Anger projection in every nonnegative order

The real integral is identified with the Poisson definition by the common
three-term recurrence and the two base moments.  Reflection removes the
imaginary sine integral.  Rotation then gives the coefficient for a physical
plane wave at an arbitrary complex coordinate, including the origin.
-/

noncomputable section

namespace FPW

open MeasureTheory
open scoped Real

private def jaPhase (n : ℕ) (x t : ℝ) : ℝ :=
  (n : ℝ) * t - x * Real.sin t

private def jaCos (n : ℕ) (x t : ℝ) : ℝ := Real.cos (jaPhase n x t)

private def jaMean (n : ℕ) (x : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..2 * π, jaCos n x t) / (2 * π)

private theorem ja_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hp : Function.Periodic f (2 * π)) (s : ℝ) :
    (∫ t in (0 : ℝ)..2 * π, f t) = ∫ t in (0 : ℝ)..2 * π, f (t + s) := by
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (2 * π) s]
  simpa only [zero_add] using hp.intervalIntegral_add_eq 0 s

private theorem ja_zero (x : ℝ) : jaMean 0 x = besselJ0 x := by
  have hp : Function.Periodic (jaCos 0 x) (2 * π) := by
    intro t
    simp [jaCos, jaPhase]
  rw [jaMean, ja_shift hp (π / 2)]
  simp [jaCos, jaPhase, besselJ0, Real.sin_add_pi_div_two]

private theorem ja_one (x : ℝ) : jaMean 1 x = besselJ1 x := by
  have hp : Function.Periodic (jaCos 1 x) (2 * π) := by
    intro t
    simp only [jaCos, jaPhase, Nat.cast_one, one_mul, Real.sin_add_two_pi]
    rw [add_sub_right_comm, Real.cos_add_two_pi]
  let f := fun t => Real.sin t * Real.cos (x * Real.cos t)
  have hf : (∫ t in (0 : ℝ)..2 * π, f t) = 0 := by
    have he : (fun t => f (2 * π - t)) = fun t => -f t := by
      funext t
      simp only [f, Real.sin_two_pi_sub, Real.cos_two_pi_sub, neg_mul]
    have h : (∫ t in (0 : ℝ)..2 * π, f (2 * π - t)) = ∫ t in (0 : ℝ)..2 * π, f t := by
      rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
    rw [he, intervalIntegral.integral_neg] at h
    linarith
  have he : (fun t => jaCos 1 x (t + π / 2)) =
      fun t => Real.cos t * Real.sin (x * Real.cos t) - f t := by
    funext t
    simp only [jaCos, jaPhase, f, Nat.cast_one, one_mul, Real.sin_add_pi_div_two,
      Real.cos_sub, Real.cos_add_pi_div_two]
    ring
  have hg : Continuous (fun t => Real.cos t * Real.sin (x * Real.cos t)) := by fun_prop
  have hc : Continuous f := by unfold f; fun_prop
  rw [jaMean, ja_shift hp (π / 2), he,
    intervalIntegral.integral_sub (hg.intervalIntegrable _ _) (hc.intervalIntegrable _ _), hf,
    sub_zero]
  rfl

private theorem ja_recurrence (n : ℕ) (x : ℝ) :
    ((n : ℝ) + 1) * jaMean (n + 1) x - x / 2 * (jaMean n x + jaMean (n + 2) x) = 0 := by
  have hadd (t : ℝ) : jaCos n x t + jaCos (n + 2) x t =
      2 * jaCos (n + 1) x t * Real.cos t := by
    unfold jaCos
    rw [Real.two_mul_cos_mul_cos, show jaPhase (n + 1) x t - t = jaPhase n x t by
      unfold jaPhase; push_cast; ring,
      show jaPhase (n + 1) x t + t = jaPhase (n + 2) x t by unfold jaPhase; push_cast; ring]
  let F := fun t => ((n : ℝ) + 1) * jaCos (n + 1) x t
  let G := fun t => x / 2 * (jaCos n x t + jaCos (n + 2) x t)
  have hF : Continuous F := by unfold F jaCos jaPhase; fun_prop
  have hG : Continuous G := by unfold G jaCos jaPhase; fun_prop
  have hc (k : ℕ) : Continuous (jaCos k x) := by unfold jaCos jaPhase; fun_prop
  have hd (t : ℝ) :
      HasDerivAt (fun u => Real.sin (jaPhase (n + 1) x u)) (F t - G t) t := by
    have hu : HasDerivAt (jaPhase (n + 1) x)
        (((n + 1 : ℕ) : ℝ) * 1 - x * Real.cos t) t :=
      ((hasDerivAt_id' t).const_mul _).sub ((Real.hasDerivAt_sin t).const_mul x)
    refine hu.sin.congr_deriv ?_
    unfold F G
    rw [hadd]
    unfold jaCos
    push_cast
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := 2 * π) (f' := fun t => F t - G t)
    (fun t _ => hd t) ((hF.sub hG).intervalIntegrable _ _)
  have hs : Real.sin (((n + 1 : ℕ) : ℝ) * (2 * π)) = 0 := by
    simpa only [sub_zero, Real.sin_zero, neg_zero] using Real.sin_nat_mul_two_pi_sub 0 (n + 1)
  rw [intervalIntegral.integral_sub (hF.intervalIntegrable _ _) (hG.intervalIntegrable _ _)] at hi
  unfold F G at hi
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((hc n).intervalIntegrable _ _) ((hc (n + 2)).intervalIntegrable _ _)]
    at hi
  simp only [jaPhase, Real.sin_two_pi, Real.sin_zero, mul_zero, sub_zero, hs] at hi
  unfold jaMean
  linear_combination (1 / (2 * π)) * hi

private theorem ja_eq_besselJ (n : ℕ) (x : ℝ) : jaMean n x = besselJ n x := by
  have h₀ : jaMean 0 x = besselJ 0 x := by rw [ja_zero, besselJ_zero_eq]
  have h₁ : jaMean 1 x = besselJ 1 x := by rw [ja_one, besselJ_one_eq]
  by_cases hx : x = 0
  · subst x
    cases n with
    | zero => exact h₀
    | succ k =>
      have h := ja_recurrence k 0
      have hn : (k : ℝ) + 1 ≠ 0 := by positivity
      simp only [zero_div, zero_mul, sub_zero, mul_eq_zero, hn, false_or] at h
      simp [h, besselJ, besselLeading]
  have hp (m : ℕ) : jaMean m x = besselJ m x ∧ jaMean (m + 1) x = besselJ (m + 1) x := by
    induction m with
    | zero => exact ⟨h₀, h₁⟩
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      have h := ja_recurrence m x
      rw [ih.1, ih.2] at h
      change jaMean (m + 2) x = besselJ (m + 2) x
      rw [besselJ_rec m hx]
      field_simp
      linarith only [h]
  exact (hp n).1

theorem besselJ_jacobi_real (n : ℕ) (x : ℝ) :
    besselJ n x =
      (∫ t in (0 : ℝ)..2 * π, Real.cos ((n : ℝ) * t - x * Real.sin t)) / (2 * π) :=
  (ja_eq_besselJ n x).symm

theorem abs_besselJ_le_one (n : ℕ) (x : ℝ) : |besselJ n x| ≤ 1 := by
  have hp : 0 < 2 * π := by positivity
  rw [← ja_eq_besselJ, jaMean, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := 2 * π) (f := jaCos n x) (C := 1)
    (fun t _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos hp] using hi

private theorem ja_exp (t : ℝ) :
    oscExp t = (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
  rw [oscExp, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

theorem besselJ_jacobi_exp (n : ℕ) (x : ℝ) :
    (∫ t in (0 : ℝ)..2 * π, oscExp ((n : ℝ) * t - x * Real.sin t)) /
      ((2 * π : ℝ) : ℂ) = (besselJ n x : ℂ) := by
  let f := fun t => oscExp (jaPhase n x t)
  let g := fun t => f (2 * π - t)
  have hf : Continuous f := by unfold f jaPhase oscExp; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have he : (∫ t in (0 : ℝ)..2 * π, g t) = ∫ t in (0 : ℝ)..2 * π, f t := by
    unfold g
    rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
  have hp (t : ℝ) : f t + g t = 2 * (jaCos n x t : ℂ) := by
    unfold g f jaCos
    have hr : jaPhase n x (2 * π - t) = (n : ℝ) * (2 * π) - jaPhase n x t := by
      unfold jaPhase
      rw [Real.sin_two_pi_sub]
      ring
    rw [hr, ja_exp, ja_exp, Real.sin_nat_mul_two_pi_sub, Real.cos_nat_mul_two_pi_sub,
      Complex.ofReal_neg]
    ring
  have heq : (∫ t in (0 : ℝ)..2 * π, f t) = ((∫ t in (0 : ℝ)..2 * π, jaCos n x t : ℝ) : ℂ) := by
    apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
    rw [← intervalIntegral.integral_ofReal,
      ← intervalIntegral.integral_const_mul (2 : ℂ) (fun t => (jaCos n x t : ℂ)),
      ← funext hp, intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
      he, two_mul]
  change (∫ t in (0 : ℝ)..2 * π, f t) / _ = _
  rw [heq, ← ja_eq_besselJ, jaMean, Complex.ofReal_div]

/-- The physical angular mode in the orientation of the inner-wall problem. -/
def besselMode (n : ℕ) (X : ℂ) : ℂ :=
  (besselJ n ‖X‖ : ℂ) * oscExp (Complex.arg X) ^ n

theorem besselMode_zero (X : ℂ) : besselMode 0 X = (besselJ0 ‖X‖ : ℂ) := by
  rw [besselMode, besselJ_zero_eq, pow_zero, mul_one]

theorem besselMode_one : besselMode 1 = besselV0 := by
  funext X
  rw [besselMode, besselJ_one_eq, pow_one, besselV0_polar]

private theorem ja_star (t : ℝ) : star (oscExp t) = oscExp (-t) := by
  rw [Complex.star_def, ja_exp, ja_exp, map_add, map_mul, Complex.conj_ofReal,
    Complex.conj_ofReal, Complex.conj_I, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg,
    mul_neg, neg_mul]

private theorem ja_nat (t : ℝ) (n : ℕ) : oscExp ((n : ℝ) * t) = oscExp t ^ n := by
  rw [oscExp, oscExp, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc, Complex.exp_nat_mul]

private theorem ja_polar_phase (X : ℂ) (t : ℝ) :
    planeWave 1 (-oscExp (t + (Complex.arg X - π / 2))) X = oscExp (-(‖X‖ * Real.sin t)) := by
  have hz : (‖X‖ : ℂ) * oscExp (Complex.arg X) = X := Complex.norm_mul_exp_arg_mul_I X
  have hc : star (-oscExp (t + (Complex.arg X - π / 2))) * X =
      -(‖X‖ : ℂ) * oscExp (π / 2 - t) := by
    rw [star_neg, ja_star]
    calc
      _ = -oscExp (-(t + (Complex.arg X - π / 2))) *
          ((‖X‖ : ℂ) * oscExp (Complex.arg X)) := by rw [hz]
      _ = -(‖X‖ : ℂ) * (oscExp (-(t + (Complex.arg X - π / 2))) * oscExp (Complex.arg X)) :=
        by ring
      _ = _ := by rw [← oscExp_add, show -(t + (Complex.arg X - π / 2)) + Complex.arg X =
        π / 2 - t by ring]
  have hr : (-(‖X‖ : ℂ) * oscExp (π / 2 - t)).re = -(‖X‖ * Real.sin t) := by
    rw [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      oscExp, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_two_sub]
    ring
  rw [planeWave, hc, hr, one_mul, oscExp, mul_comm Complex.I]

theorem besselMode_jacobi (n : ℕ) (X : ℂ) :
    waveAngularIntegral (fun t => oscExp t ^ n) X / ((2 * π : ℝ) : ℂ) =
      (-Complex.I) ^ n * besselMode n X := by
  let f := fun t => oscExp t ^ n * planeWave 1 (-oscExp t) X
  have hper : Function.Periodic f (2 * π) := by
    intro t
    simp only [f, oscExp_add_period]
  have hq : oscExp (Complex.arg X - π / 2) = oscExp (Complex.arg X) * -Complex.I := by
    rw [sub_eq_add_neg, oscExp_add]
    have hh : oscExp (-(π / 2)) = -Complex.I := by
      rw [ja_exp, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two,
        Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul, zero_add]
    rw [hh]
  have hf : (fun t => f (t + (Complex.arg X - π / 2))) = fun t =>
      (oscExp (Complex.arg X) * -Complex.I) ^ n *
        oscExp ((n : ℝ) * t - ‖X‖ * Real.sin t) := by
    funext t
    unfold f
    rw [ja_polar_phase, oscExp_add, hq, mul_pow, sub_eq_add_neg, oscExp_add, ja_nat]
    ring
  change (∫ t in (0 : ℝ)..2 * π, f t) / _ = _
  rw [ja_shift hper (Complex.arg X - π / 2), hf, intervalIntegral.integral_const_mul,
    mul_div_assoc, besselJ_jacobi_exp, besselMode, mul_pow]
  ring

theorem besselMode_as_integral (n : ℕ) :
    besselMode n =
      (((-Complex.I) ^ n)⁻¹ / ((2 * π : ℝ) : ℂ)) • waveAngularIntegral (fun t => oscExp t ^ n) := by
  funext X
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_div_assoc, besselMode_jacobi,
    ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n (neg_ne_zero.mpr Complex.I_ne_zero)), one_mul]

theorem besselMode_helmholtz (n : ℕ) (D : Set ℂ) : Helmholtz 1 (besselMode n) D := by
  rw [besselMode_as_integral]
  exact (waveAngularIntegral_helmholtz (w := fun t => oscExp t ^ n)
    (by unfold oscExp; fun_prop) D).smul _

end FPW
