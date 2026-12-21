import FPW.Focus
import FPW.HankelPhysical
import FPW.RingEstimate

/-!
# The physical zeroth-order outgoing kernel on the circular array

The coefficient obtained from the outgoing integral agrees with the
coefficient used in the angular focusing calculation.
-/

noncomputable section

namespace FPW

open scoped Real

/-- Real and imaginary normalization of the outgoing coefficient in (10). -/
theorem focusGamma_cartesian : focusGamma = (1 - Complex.I) / (√π : ℂ) := by
  have he : oscExp (-(π / 4)) = ((√2 / 2 : ℝ) : ℂ) * (1 - Complex.I) := by
    rw [oscExp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four, Complex.ofReal_neg]
    ring
  have hsc : √(2 / π) * (√2 / 2) = 1 / √π := by
    rw [Real.sqrt_div (by norm_num)]
    field_simp
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [focusGamma, he, ← mul_assoc, ← Complex.ofReal_mul, hsc,
    Complex.ofReal_div, Complex.ofReal_one]
  ring

theorem physicalGamma_eq_focusGamma : physicalGamma = focusGamma :=
  physicalGamma_eq.trans focusGamma_cartesian.symm

theorem physicalH0_ringRemainder :
    RingRadialRemainder physicalH0 focusGamma (‖focusGamma‖ / 8) := by
  intro t ht
  have ht' : 0 < t := by linarith
  have h := physicalH0_far ht'
  rw [physicalGamma_eq_focusGamma] at h
  have he : t ^ ((3 : ℝ) / 2) = t * √t := by
    rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by ring,
      Real.rpow_add ht', Real.rpow_one]
  rw [he, div_div, ← mul_assoc]
  exact h

/-- Constant independent of the number of disks or the Fourier mode. -/
def physicalRingConstant : ℝ :=
  2 * (‖focusGamma‖ / 8 * 48 + ‖focusGamma‖ * (12 * π + 18))

theorem physicalRingConstant_nonneg : 0 ≤ physicalRingConstant := by
  unfold physicalRingConstant
  positivity

theorem physicalH0_ringNorm {N : ℕ} [NeZero N] :
    ringL2OpNorm (microRingMatrix N physicalH0) ≤
      physicalRingConstant * (N : ℝ) ^ ((1 : ℝ) / 3) :=
  microRing_opNorm_cuberoot physicalH0_ringRemainder

theorem physicalH0_ringVec {N : ℕ} [NeZero N] (x : ZMod N → ℂ) :
    ringL2 (Matrix.mulVec (microRingMatrix N physicalH0) x) ≤
      physicalRingConstant * (N : ℝ) ^ ((1 : ℝ) / 3) * ringL2 x :=
  microRing_mulVec_cuberoot physicalH0_ringRemainder x

end FPW
