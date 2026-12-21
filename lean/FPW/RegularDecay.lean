import FPW.RegularFourier
import FPW.BesselAsymptotic

/-!
# Geometric control of regular radial coefficients

Test high orders on the bounding circle and low orders on a fixed smaller
circle. Both choices give a strictly positive normalized Bessel factor.
The estimate therefore also applies at radii supporting a Dirichlet mode.
-/

noncomputable section

namespace FPW.RegularFourier

open Filter MeasureTheory Topology Set Metric
open scoped Real

variable {v : ℂ → ℂ} {R r b B : ℝ}

theorem coeff_norm_le (n : ℤ) (hbnd : ∀ z ∈ closedBall (0 : ℂ) b, ‖v z‖ ≤ B)
    (hr : r ∈ Icc 0 b) : ‖coeff v n r‖ ≤ B := by
  apply mean_norm_le
  intro t
  apply hbnd
  rw [mem_closedBall, dist_zero_right, norm_point, abs_of_nonneg hr.1]
  exact hr.2

theorem leading_nonneg (m : ℕ) (hr : 0 ≤ r) : 0 ≤ besselLeading m r := by
  unfold besselLeading
  positivity

theorem leading_scale (m : ℕ) (hb : 0 < b) (r : ℝ) :
    besselLeading m r = besselLeading m b * (r / b) ^ m := by
  rw [besselLeading, besselLeading, div_mul_eq_mul_div, ← mul_pow,
    show b / 2 * (r / b) = r / 2 by field_simp]

theorem shape_abs_le_one (m : ℕ) (r : ℝ) : |besselShape m r| ≤ 1 := by
  refine abs_le.mpr ⟨?_, besselShape_le_one m r⟩
  apply (le_div_iff₀ (besselMoment_zero_pos m)).mpr
  rw [neg_one_mul, besselMoment_zero, ← intervalIntegral.integral_neg, besselMoment]
  apply intervalIntegral.integral_mono_on (by positivity)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro t _
  have hw : 0 ≤ Real.sin t ^ (2 * m) := by rw [pow_mul]; positivity
  simpa only [mul_neg_one] using
    mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (r * Real.cos t)) hw

theorem abs_besselJ_le_leading (m : ℕ) (hr : 0 ≤ r) : |besselJ m r| ≤ besselLeading m r := by
  rw [besselJ, abs_mul, abs_of_nonneg (leading_nonneg m hr)]
  exact mul_le_of_le_one_right (leading_nonneg m hr) (shape_abs_le_one m r)

private theorem test_circle (hv : Helmholtz 1 v (ball 0 R)) (n : ℤ)
    (hbR : b < R) (hbnd : ∀ z ∈ closedBall (0 : ℂ) b, ‖v z‖ ≤ B)
    (hr : r ∈ Ioc 0 b) (hm : r ^ 2 ≤ 2 * ((n.natAbs : ℝ) + 1)) :
    ‖scalar v R n‖ * besselLeading n.natAbs r ≤ 2 * B := by
  have h : (1 : ℝ) / 2 ≤ besselShape n.natAbs r := by
    refine le_trans ?_ (besselShape_lower _ _)
    have hh : r ^ 2 / (4 * ((n.natAbs : ℝ) + 1)) ≤ 1 / 2 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith only [hm])
    linarith only [hh]
  have hf := coeff_norm_le n hbnd (r := r) ⟨hr.1.le, hr.2⟩
  rw [coeff_eq_besselJ hv n ⟨hr.1, hr.2.trans_lt hbR⟩, norm_mul,
    Complex.norm_real, Real.norm_eq_abs] at hf
  have hp := (mul_le_mul_of_nonneg_left (le_abs_self _) (norm_nonneg _)).trans hf
  rw [besselJ, ← mul_assoc] at hp
  linarith only [hp, mul_le_mul_of_nonneg_left h
    (mul_nonneg (norm_nonneg (scalar v R n)) (leading_nonneg n.natAbs hr.1.le))]

def evalConstant (b : ℝ) : ℝ := 2 * (b / min b 1) ^ ⌈b ^ 2⌉₊

theorem evalConstant_pos (hb : 0 < b) : 0 < evalConstant b := by
  unfold evalConstant
  positivity

theorem scalar_bound (hv : Helmholtz 1 v (ball 0 R)) (n : ℤ)
    (hb : 0 < b) (hbR : b < R) (hbnd : ∀ z ∈ closedBall (0 : ℂ) b, ‖v z‖ ≤ B) :
    ‖scalar v R n‖ * besselLeading n.natAbs b ≤ evalConstant b * B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hbnd 0 (mem_closedBall_self hb.le))
  have hs : 0 < min b 1 := lt_min hb one_pos
  have hbase : 1 ≤ b / min b 1 := (one_le_div hs).mpr (min_le_left _ _)
  unfold evalConstant
  rcases le_total ⌈b ^ 2⌉₊ n.natAbs with hn | hn
  · have hm : b ^ 2 ≤ (n.natAbs : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hn)
    exact (test_circle hv n hbR hbnd ⟨hb, le_rfl⟩ (by linarith)).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num)
        (one_le_pow₀ hbase)) hB)
  · have hm : (min b 1) ^ 2 ≤ 1 := pow_le_one₀ hs.le (min_le_right _ _)
    have h := test_circle hv n hbR hbnd ⟨hs, min_le_left _ _⟩ (by linarith)
    rw [leading_scale n.natAbs hs b, ← mul_assoc, mul_right_comm (2 : ℝ)]
    exact mul_le_mul h (pow_le_pow_right₀ hbase hn) (by positivity) (by positivity)

theorem scalar_scaled_bound (hv : Helmholtz 1 v (ball 0 R)) (n : ℤ)
    (hb : 0 < b) (hbR : b < R) (hbnd : ∀ z ∈ closedBall (0 : ℂ) b, ‖v z‖ ≤ B)
    (hr : 0 ≤ r) :
    ‖scalar v R n‖ * besselLeading n.natAbs r ≤
      evalConstant b * B * (r / b) ^ n.natAbs := by
  rw [leading_scale n.natAbs hb r, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (scalar_bound hv n hb hbR hbnd) (by positivity)

theorem coeff_decay (hv : Helmholtz 1 v (ball 0 R)) (n : ℤ)
    (hb : 0 < b) (hbR : b < R) (hbnd : ∀ z ∈ closedBall (0 : ℂ) b, ‖v z‖ ≤ B)
    (hr : r ∈ Ico 0 R) :
    ‖coeff v n r‖ ≤ evalConstant b * B * (r / b) ^ n.natAbs := by
  rw [coeff_eq_besselJ_nonneg hv n hr, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (abs_besselJ_le_leading n.natAbs hr.1)
    (norm_nonneg _)).trans (scalar_scaled_bound hv n hb hbR hbnd hr.1)

theorem scalar_4A_bound {A : ℝ} (hA : 0 < A) (hv : Helmholtz 1 v (ball 0 (5 * A)))
    (n : ℤ) (hbnd : ∀ z ∈ closedBall (0 : ℂ) (9 / 2 * A), ‖v z‖ ≤ B) :
    ‖scalar v (5 * A) n‖ * besselLeading n.natAbs (4 * A) ≤
      evalConstant (9 / 2 * A) * B * (8 / 9) ^ n.natAbs := by
  have h := scalar_scaled_bound hv n (by positivity) (by linarith) hbnd
    (show 0 ≤ 4 * A by positivity)
  rwa [show 4 * A / (9 / 2 * A) = 8 / 9 by field_simp; norm_num] at h

end FPW.RegularFourier
