import FPW.Prelude
import Mathlib.Analysis.SpecialFunctions.Integrals.LogTrigonometric
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.LinearCombination

/-!
# Angular integrals of the logarithmic chord kernel

On the half-angle interval, differentiate
exp((2n + 1)it) sin(t) (log 2 + log(sin t)).
The primitive is continuous even at both endpoints. This gives a recurrence
for adjacent modes without integrating the singular logarithmic derivative.
-/

noncomputable section

namespace FPW

open MeasureTheory Set
open scoped Real

namespace LogCircleAux

def halfLog (t : ℝ) : ℝ := Real.log 2 + Real.log (Real.sin t)

def wave (u : ℂ) (t : ℝ) : ℂ := Complex.exp (u * (t : ℂ) * Complex.I)

def evenWave (n : ℤ) := wave (2 * (n : ℂ))

def moment (n : ℤ) : ℂ := ∫ t in (0 : ℝ)..π, evenWave n t * (halfLog t : ℂ)

theorem halfLog_int : IntervalIntegrable halfLog volume 0 π := by
  have hc : IntervalIntegrable (fun _ : ℝ => Real.log 2) volume 0 π :=
    intervalIntegrable_const
  exact hc.add intervalIntegrable_log_sin

theorem halfLog_complex_int :
    IntervalIntegrable (fun t => (halfLog t : ℂ)) volume 0 π := by
  exact ⟨halfLog_int.1.ofReal, halfLog_int.2.ofReal⟩

theorem moment_zero : moment 0 = 0 := by
  simp only [moment, evenWave, wave, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
    one_mul]
  rw [intervalIntegral.integral_ofReal]
  have h : (∫ t in (0 : ℝ)..π, halfLog t) = 0 := by
    have hc : IntervalIntegrable (fun _ : ℝ => Real.log 2) volume 0 π :=
      intervalIntegrable_const
    have hs : IntervalIntegrable (fun t => Real.log (Real.sin t)) volume 0 π :=
      intervalIntegrable_log_sin
    unfold halfLog
    rw [intervalIntegral.integral_add hc hs,
      intervalIntegral.integral_const, integral_log_sin_zero_pi, smul_eq_mul]
    ring
  rw [h, Complex.ofReal_zero]

theorem wave_continuous (u : ℂ) : Continuous (wave u) := by
  unfold wave
  fun_prop

theorem wave_deriv (u : ℂ) (t : ℝ) :
    HasDerivAt (wave u) (u * Complex.I * wave u t) t := by
  have hd := ((((hasDerivAt_id' t).ofReal_comp).const_mul u).mul_const Complex.I).cexp
  unfold wave
  simpa only [Complex.ofReal_one, mul_one, mul_comm] using hd

theorem evenWave_int (n : ℤ) : IntervalIntegrable (evenWave n) volume 0 π :=
  (wave_continuous _).intervalIntegrable _ _

theorem weighted_int (n : ℤ) :
    IntervalIntegrable (fun t => evenWave n t * (halfLog t : ℂ)) volume 0 π :=
  halfLog_complex_int.continuousOn_mul (wave_continuous _).continuousOn

theorem evenWave_integral (n : ℤ) :
    (∫ t in (0 : ℝ)..π, evenWave n t) = if n = 0 then (π : ℂ) else 0 := by
  split_ifs with hn
  · simp [hn, evenWave, wave, intervalIntegral.integral_const, Complex.real_smul]
  have hi : IntervalIntegrable
      (fun t => 2 * (n : ℂ) * Complex.I * evenWave n t) volume 0 π :=
    (evenWave_int n).const_mul _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := evenWave n) (fun t _ => wave_deriv _ t) hi
  have hp : evenWave n π = 1 := by
    unfold evenWave wave
    rw [show 2 * (n : ℂ) * (π : ℂ) * Complex.I = n * (2 * π * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I]
  have hz : evenWave n 0 = 1 := by simp [evenWave, wave]
  rw [intervalIntegral.integral_const_mul, hp, hz, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_left (by simp [hn, Complex.I_ne_zero])

def weight (t : ℝ) : ℝ := Real.sin t * halfLog t

theorem weight_continuous : Continuous weight := by
  have hc := (Real.continuous_sin.mul (continuous_const (y := Real.log 2))).add
    (Real.continuous_mul_log.comp Real.continuous_sin)
  unfold weight halfLog
  simp only [mul_add]
  exact hc

theorem weight_deriv (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) π) :
    HasDerivAt weight (Real.cos t * (halfLog t + 1)) t := by
  have hs := Real.hasDerivAt_sin t
  have hd := (hs.mul_const (Real.log 2)).add
    ((Real.hasDerivAt_mul_log (Real.sin_pos_of_mem_Ioo ht).ne').comp t hs)
  have hw : weight = (fun y => Real.sin y * Real.log 2) +
      (fun x => x * Real.log x) ∘ Real.sin := by
    funext y
    simp only [weight, halfLog, Pi.add_apply, Function.comp_apply, mul_add]
  rw [hw, show Real.cos t * (halfLog t + 1) =
      Real.cos t * Real.log 2 + (Real.log (Real.sin t) + 1) * Real.cos t by
    unfold halfLog
    ring]
  exact hd

def prim (n : ℤ) (t : ℝ) : ℂ :=
  wave (2 * (n : ℂ) + 1) t * (weight t : ℂ)

def rhs (n : ℤ) (t : ℝ) : ℂ :=
  (((n + 1 : ℤ) : ℂ) * (evenWave (n + 1) t * (halfLog t : ℂ)) -
    (n : ℂ) * (evenWave n t * (halfLog t : ℂ))) +
    (1 / 2 : ℂ) * (evenWave (n + 1) t + evenWave n t)

theorem evenWave_next (n : ℤ) (t : ℝ) :
    evenWave (n + 1) t = wave (2 * (n : ℂ) + 1) t *
      ((Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I) := by
  rw [Complex.ofReal_cos, Complex.ofReal_sin, Complex.cos_add_sin_I]
  unfold evenWave wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem evenWave_prev (n : ℤ) (t : ℝ) :
    evenWave n t = wave (2 * (n : ℂ) + 1) t *
      ((Real.cos t : ℂ) - (Real.sin t : ℂ) * Complex.I) := by
  rw [Complex.ofReal_cos, Complex.ofReal_sin, Complex.cos_sub_sin_I]
  unfold evenWave wave
  rw [← Complex.exp_add]
  congr 1
  ring

theorem prim_deriv (n : ℤ) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) π) :
    HasDerivAt (prim n) (rhs n t) t := by
  have hd := (wave_deriv (2 * (n : ℂ) + 1) t).mul (weight_deriv t ht).ofReal_comp
  have he : rhs n t =
      ((2 * (n : ℂ) + 1) * Complex.I * wave (2 * (n : ℂ) + 1) t) * (weight t : ℂ) +
      wave (2 * (n : ℂ) + 1) t * ((Real.cos t * (halfLog t + 1) : ℝ) : ℂ) := by
    rw [rhs, evenWave_next, evenWave_prev n t, weight]
    push_cast
    ring
  rw [he]
  exact hd

theorem recurrence (n : ℤ) :
    ((n + 1 : ℤ) : ℂ) * moment (n + 1) - (n : ℂ) * moment n +
    (1 / 2 : ℂ) * ((if n + 1 = 0 then (π : ℂ) else 0) +
                    (if n = 0 then (π : ℂ) else 0)) = 0 := by
  have hc : Continuous (prim n) :=
    (wave_continuous _).mul (Complex.continuous_ofReal.comp weight_continuous)
  have ha := ((weighted_int (n + 1)).const_mul ((n + 1 : ℤ) : ℂ)).sub
    ((weighted_int n).const_mul (n : ℂ))
  have hb := ((evenWave_int (n + 1)).add (evenWave_int n)).const_mul (1 / 2 : ℂ)
  have hint : IntervalIntegrable (rhs n) volume 0 π := ha.add hb
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    Real.pi_pos.le hc.continuousOn (prim_deriv n) hint
  unfold rhs at h
  rw [intervalIntegral.integral_add ha hb,
    intervalIntegral.integral_sub ((weighted_int (n + 1)).const_mul _)
      ((weighted_int n).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (evenWave_int (n + 1)) (evenWave_int n),
    evenWave_integral, evenWave_integral] at h
  simpa only [prim, weight, Real.sin_pi, Real.sin_zero, zero_mul, Complex.ofReal_zero,
    mul_zero, sub_zero, moment] using h

theorem moment_succ (k : ℕ) :
    (((k : ℤ) + 1 : ℤ) : ℂ) * moment ((k : ℤ) + 1) = -(π : ℂ) / 2 := by
  induction k with
  | zero =>
    have h := recurrence 0
    norm_num at h ⊢
    linear_combination h
  | succ k ih =>
    have h := recurrence ((k : ℤ) + 1)
    rw [if_neg (by omega), if_neg (by omega)] at h
    rw [Nat.cast_succ]
    linear_combination h + ih

theorem moment_neg (n : ℤ) : moment (-n) = moment n := by
  have h := intervalIntegral.integral_comp_sub_left
    (fun x => evenWave n x * (halfLog x : ℂ)) π (a := 0) (b := π)
  rw [sub_self, sub_zero] at h
  rw [moment, moment, ← h]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have he : evenWave n (π - t) = evenWave (-n) t := by
    unfold evenWave wave
    rw [Complex.ofReal_sub,
      show 2 * (n : ℂ) * ((π : ℂ) - (t : ℂ)) * Complex.I =
        (n : ℂ) * (2 * π * Complex.I) + 2 * ((-n : ℤ) : ℂ) * (t : ℂ) * Complex.I by
          push_cast
          ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  rw [he, halfLog, halfLog, Real.sin_pi_sub]

theorem moment_eval (n : ℤ) :
    moment n = (π : ℂ) * (if n = 0 then 0 else -(1 : ℂ) / (2 * (n.natAbs : ℂ))) := by
  by_cases hn : n = 0
  · simp [hn, moment_zero]
  have ha : (0 : ℤ) < |n| := abs_pos.mpr hn
  obtain ⟨m, hm⟩ : ∃ m : ℕ, |n| = (m : ℤ) + 1 := ⟨(|n| - 1).toNat, by omega⟩
  have h : ((|n| : ℤ) : ℂ) * moment |n| = -(π : ℂ) / 2 := by
    rw [hm]
    exact moment_succ m
  have habs : moment |n| = moment n := by
    rcases abs_choice n with h₁ | h₁
    · rw [h₁]
    · rw [h₁, moment_neg]
  rw [habs, ← Int.natCast_natAbs, Int.cast_natCast] at h
  have hn' : (n.natAbs : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [if_neg hn, ← mul_div_assoc]
  apply (eq_div_iff (mul_ne_zero two_ne_zero hn')).mpr
  linear_combination 2 * h

theorem chord_halfLog (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) π) :
    Real.log ‖Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I) - 1‖ = halfLog t := by
  have hs := Real.sin_pos_of_mem_Ioo ht
  rw [mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
    mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0),
    Real.norm_of_nonneg (by positivity), Real.log_mul two_ne_zero hs.ne']
  rfl

end LogCircleAux

open LogCircleAux

/-- Normalized angular Fourier integral of the logarithmic chord kernel. -/
def logCircleCoeff (n : ℤ) : ℂ :=
  (2 * (π : ℂ))⁻¹ * ∫ t in (0 : ℝ)..2 * π,
    Complex.exp (-(n : ℂ) * (t : ℂ) * Complex.I) *
    (Real.log ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ : ℂ)

/-- The singular endpoints are harmless under the open-interval congruence. -/
theorem logCircleCoeff_eq (n : ℤ) :
    logCircleCoeff n = if n = 0 then 0 else -(1 : ℂ) / (2 * (n.natAbs : ℂ)) := by
  have hs := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := π)
    (fun t : ℝ => Complex.exp (-(n : ℂ) * (t : ℂ) * Complex.I) *
      (Real.log ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ : ℂ)) 2
  rw [mul_zero] at hs
  have hu : (∫ t in (0 : ℝ)..π,
      Complex.exp (-(n : ℂ) * ((2 * t : ℝ) : ℂ) * Complex.I) *
      (Real.log ‖Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I) - 1‖ : ℂ)) =
      moment (-n) := by
    refine intervalIntegral.integral_congr_uIoo ?_
    rw [uIoo_of_le Real.pi_pos.le]
    intro t ht
    dsimp only
    rw [chord_halfLog t ht, evenWave, wave]
    congr 2
    push_cast
    ring
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [logCircleCoeff, ← hs, hu, moment_neg, moment_eval, Complex.real_smul]
  push_cast
  field_simp

theorem logCircleCoeff_zero : logCircleCoeff 0 = 0 := by
  simp [logCircleCoeff_eq]

theorem logCircleCoeff_ne_zero {n : ℤ} (hn : n ≠ 0) :
    logCircleCoeff n = -(1 : ℂ) / (2 * (n.natAbs : ℂ)) := by
  rw [logCircleCoeff_eq, if_neg hn]

end FPW
