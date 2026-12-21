import FPW.RegularEvaluation
import FPW.BesselJacobi
import FPW.RegularDecay

/-!
# Signed regular waves and rotation

Using the same angular integral for both signs makes the derivative ladder
valid across zero, with no quotient by the physical radius.
-/

noncomputable section

namespace FPW.RegularInput

open Filter Set Metric Topology
open scoped Real

def angular (n : ℤ) (t : ℝ) : ℂ := oscExp ((n : ℝ) * t)

theorem continuous_angular (n : ℤ) : Continuous (angular n) := by
  unfold angular oscExp
  fun_prop

theorem angular_zpow (n : ℤ) (t : ℝ) : angular n t = oscExp t ^ n := by
  unfold angular oscExp
  rw [← Complex.exp_int_mul]
  push_cast
  ring_nf

theorem angular_add (n : ℤ) (s t : ℝ) : angular n (s + t) = angular n s * angular n t := by
  rw [angular, mul_add, oscExp_add]
  rfl

theorem angular_mul (n m : ℤ) (t : ℝ) :
    angular (n + m) t = angular n t * angular m t := by
  rw [angular, Int.cast_add, add_mul, oscExp_add]
  rfl

theorem angular_nat (n : ℕ) (t : ℝ) : angular n t = oscExp t ^ n := by
  rw [angular_zpow, zpow_natCast]

theorem osc_star (t : ℝ) : star (oscExp t) = oscExp (-t) := by
  rw [Complex.star_def, oscExp, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, oscExp, Complex.ofReal_neg, neg_mul, mul_neg]

theorem angular_rotate (n : ℤ) (α : ℝ) {x : ℂ} (hx : x ≠ 0) :
    angular n (oscExp α * x).arg = angular n α * angular n x.arg := by
  have h : oscExp (oscExp α * x).arg = oscExp α * oscExp x.arg := by
    have hp : (‖x‖ : ℂ) * oscExp x.arg = x := Complex.norm_mul_exp_arg_mul_I x
    have hq := Complex.norm_mul_exp_arg_mul_I (oscExp α * x)
    rw [norm_mul, norm_oscExp, one_mul] at hq
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx))
    rw [mul_left_comm (‖x‖ : ℂ) (oscExp α), hp]
    exact hq
  rw [angular_zpow, h, mul_zpow, angular_zpow, angular_zpow]

theorem mode_rotate (R : ℝ) (n : ℤ) (α : ℝ) (x : ℂ) :
    mode R n (oscExp α * x) = angular n α * mode R n x := by
  by_cases hx : x = 0
  · subst x
    by_cases hn : n = 0
    · simp [hn, angular, oscExp]
    have hm : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
    simp [mode, zero_pow hm]
  unfold mode
  rw [norm_mul, norm_oscExp, one_mul, ← angular, angular_rotate n α hx]
  unfold angular
  ring

theorem phase_angular (α : ℝ) (n : ℤ) :
    phase α n = oscExp α * angular n (-α) := by
  rw [phase, angular, ← oscExp_add, oscExp]
  congr 1
  push_cast
  ring

theorem evaluate_rotation (R α : ℝ) (v : V) (x : ℂ) :
    evaluate R (rotation α v) x = oscExp α * evaluate R v (oscExp (-α) * x) := by
  by_cases hx : ‖x‖ < R
  · have hy : ‖oscExp (-α) * x‖ < R := by rwa [norm_mul, norm_oscExp, one_mul]
    rw [evaluate_apply hx, evaluate_apply hy, ← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [rotation_apply, phase_angular, mode_rotate]
    ring
  have hy : ¬‖oscExp (-α) * x‖ < R := by rwa [norm_mul, norm_oscExp, one_mul]
  change (if ‖x‖ < R then _ else (0 : ℂ)) = _ * (if ‖oscExp (-α) * x‖ < R then _ else 0)
  rw [if_neg hx, if_neg hy, mul_zero]

def wave (n : ℤ) (x : ℂ) : ℂ :=
  waveAngularIntegral (angular n) x / ((2 * π : ℝ) : ℂ)

theorem wave_nat (n : ℕ) (x : ℂ) : wave n x = (-Complex.I) ^ n * besselMode n x := by
  rw [wave, show angular (n : ℤ) = (fun t => oscExp t ^ n) by funext t; exact angular_nat n t]
  exact besselMode_jacobi n x

private theorem wave_reflect (n : ℕ) (x : ℂ) : wave (-(n : ℤ)) x = wave n (star x) := by
  unfold wave waveAngularIntegral
  congr 1
  let f := fun t => angular n t * planeWave 1 (-oscExp t) (star x)
  have h (t : ℝ) : angular (-(n : ℤ)) t * planeWave 1 (-oscExp t) x = f (2 * π - t) := by
    have hw : planeWave 1 (-oscExp (-t)) (star x) = planeWave 1 (-oscExp t) x := by
      rw [← osc_star]
      unfold planeWave
      rw [star_neg, star_star, star_neg]
      simp [Complex.mul_re]
    have ha : angular (-(n : ℤ)) t = angular n (-t) := by
      rw [angular, angular, Int.cast_neg, neg_mul, mul_neg]
    unfold f
    rw [show 2 * π - t = -t + 2 * π by ring, oscExp_add_period, hw,
      angular_zpow (n : ℤ), oscExp_add_period, ha, angular_zpow]
  simp_rw [h]
  rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]

private theorem osc_star_arg (x : ℂ) : oscExp (star x).arg = oscExp (-x.arg) := by
  by_cases hx : x = 0
  · simp [hx]
  have h : (‖x‖ : ℂ) * oscExp x.arg = x := Complex.norm_mul_exp_arg_mul_I x
  have hh := congrArg star h
  rw [star_mul, osc_star, show star (‖x‖ : ℂ) = (‖x‖ : ℂ) by simp,
    mul_comm] at hh
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx))
  rw [hh]
  simpa only [norm_star, oscExp] using Complex.norm_mul_exp_arg_mul_I (star x)

theorem wave_eq (n : ℤ) (x : ℂ) :
    wave n x = (-Complex.I) ^ n.natAbs *
        ((besselJ n.natAbs ‖x‖ : ℂ) * angular n x.arg) := by
  obtain ⟨m,rfl|rfl⟩ := Int.eq_nat_or_neg n
  · rw [wave_nat, besselMode, angular_nat, Int.natAbs_natCast]
  · rw [wave_reflect, wave_nat, besselMode, norm_star, osc_star_arg, Int.natAbs_neg,
      Int.natAbs_natCast, ← angular_nat]
    rw [angular, angular, Int.cast_neg, neg_mul, mul_neg]

theorem wave_norm_le (n : ℤ) (x : ℂ) :
    ‖wave n x‖ ≤ besselLeading n.natAbs ‖x‖ := by
  rw [wave_eq, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul,
    norm_mul, angular, norm_oscExp, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact RegularFourier.abs_besselJ_le_leading _ (norm_nonneg _)

theorem wave_mode {R : ℝ} (hR : 0 < R) (n : ℤ) (x : ℂ) :
    wave n x = ((-Complex.I) ^ n.natAbs * (besselLeading n.natAbs R : ℂ)) * mode R n x := by
  rw [wave_eq, mul_assoc, mode_identity hR, angular]

end FPW.RegularInput
