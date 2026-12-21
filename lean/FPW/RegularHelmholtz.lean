import FPW.RegularWaveSeries

/-!
# Every bounded local input yields a regular Helmholtz field

No root avoidance condition is imposed on the radius. The transition to
the regular angular integrals divides only by the nonzero leading power.
-/

noncomputable section

namespace FPW.RegularInput

open Set Metric BoundedContinuousFunction

def waveCoeffs (R : ℝ) (v : V) (n : ℤ) : ℂ :=
  v n / ((-Complex.I) ^ n.natAbs * (besselLeading n.natAbs R : ℂ))

theorem leading_pos {R : ℝ} (hR : 0 < R) (n : ℕ) : 0 < besselLeading n R := by
  unfold besselLeading
  positivity

theorem waveCoeffs_converge {R : ℝ} (hR : 0 < R) (v : V) :
    Converges R (waveCoeffs R v) 0 := by
  intro b hb
  have ht := div_nonneg hb.1.le hR.le
  have hs := (summable_bilateral ht ((div_lt_one hR).mpr hb.2)).mul_left ‖v‖
  apply Summable.of_nonneg_of_le
    (fun _ => mul_nonneg (norm_nonneg _) (RegularFourier.leading_nonneg _ hb.1.le)) _ hs
  intro n
  have hp := leading_pos hR n.natAbs
  rw [waveCoeffs, norm_div, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul,
    Complex.norm_of_nonneg hp.le, add_zero, RegularFourier.leading_scale n.natAbs hR b,
    ← mul_assoc, div_mul_cancel₀ _ hp.ne']
  exact mul_le_mul_of_nonneg_right (norm_coe_le_norm v n) (pow_nonneg ht _)

theorem waveSeries_evaluate {R : ℝ} (hR : 0 < R) (v : V) :
    EqOn (waveSeries (waveCoeffs R v) 0) (evaluate R v) (ball 0 R) := by
  intro x hx
  rw [evaluate_apply (mem_ball_zero_iff.mp hx), waveSeries]
  apply tsum_congr
  intro n
  have hp : (-Complex.I) ^ n.natAbs * (besselLeading n.natAbs R : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero))
      (Complex.ofReal_ne_zero.mpr (leading_pos hR _).ne')
  rw [add_zero, wave_mode hR, waveCoeffs, ← mul_assoc, div_mul_cancel₀ _ hp]

theorem evaluate_helmholtz (R : ℝ) (v : V) : Helmholtz 1 (evaluate R v) (ball 0 R) := by
  by_cases hR : 0 < R
  · exact (waveCoeffs_converge hR v).helmholtz.congr isOpen_ball (waveSeries_evaluate hR v)
  rw [ball_eq_empty.mpr (le_of_not_gt hR)]
  exact ⟨contDiffOn_empty, fun _ h => h.elim⟩

theorem evaluate_base_eqOn (R : ℝ) :
    EqOn (evaluate R (base R)) besselV0 (ball 0 R) :=
  fun _ hx => evaluate_base (mem_ball_zero_iff.mp hx)

end FPW.RegularInput
