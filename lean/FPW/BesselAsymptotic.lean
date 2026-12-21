import FPW.BesselOrders
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Large-order estimates for Jₙ

The normalized Poisson moment has mass one at x = 0.  Its loss is bounded
by half the phase variance.  The exact second moment of cos t with this
weight is 1 / (2(n+1)).  This gives a uniform relative estimate on every
bounded interval away from zero and a removable normalized value at zero.
-/

noncomputable section

namespace FPW

open Filter MeasureTheory Topology Set
open scoped Real

private theorem sin_even_nonneg (n : ℕ) (t : ℝ) : 0 ≤ Real.sin t ^ (2 * n) := by
  rw [pow_mul]
  positivity

theorem besselMoment_le_zeroMoment (n : ℕ) (x : ℝ) : besselMoment n x ≤ besselMoment n 0 := by
  rw [besselMoment_zero, besselMoment]
  apply intervalIntegral.integral_mono_on (by positivity)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro t _
  exact mul_le_of_le_one_right (sin_even_nonneg n t) (Real.cos_le_one _)

theorem besselMoment_lower (n : ℕ) (x : ℝ) :
    besselMoment n 0 - x ^ 2 / 2 * (besselMoment n 0 - besselMoment (n + 1) 0) ≤
      besselMoment n x := by
  let w := fun t => Real.sin t ^ (2 * n)
  let v := fun t => Real.sin t ^ (2 * (n + 1))
  let F := fun t => w t - x ^ 2 / 2 * (w t - v t)
  let G := fun t => w t * Real.cos (x * Real.cos t)
  have hw : Continuous w := by unfold w; fun_prop
  have hv : Continuous v := by unfold v; fun_prop
  have hu : Continuous (fun t => x ^ 2 / 2 * (w t - v t)) := continuous_const.mul (hw.sub hv)
  have hb : Continuous (fun t => w t - v t) := hw.sub hv
  have hF : Continuous F := hw.sub hu
  have hG : Continuous G := by unfold G; fun_prop
  have hp (t : ℝ) : F t ≤ G t := by
    have hs : w t - v t = w t * Real.cos t ^ 2 := by
      unfold w v
      rw [Nat.mul_add, Nat.mul_one, pow_add]
      linear_combination -Real.sin t ^ (2 * n) * Real.sin_sq_add_cos_sq t
    unfold F G
    rw [hs]
    calc
      _ = w t * (1 - (x * Real.cos t) ^ 2 / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left Real.one_sub_sq_div_two_le_cos (sin_even_nonneg n t)
  have h := intervalIntegral.integral_mono_on (μ := volume) (show (0 : ℝ) ≤ 2 * π by positivity)
    (hF.intervalIntegrable _ _) (hG.intervalIntegrable _ _) (fun t _ => hp t)
  unfold F at h
  rw [intervalIntegral.integral_sub (hw.intervalIntegrable _ _) (hu.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hw.intervalIntegrable _ _) (hv.intervalIntegrable _ _)] at h
  rw [besselMoment_zero, besselMoment_zero]
  exact h

theorem besselShape_le_one (n : ℕ) (x : ℝ) : besselShape n x ≤ 1 :=
  (div_le_one (besselMoment_zero_pos n)).mpr (besselMoment_le_zeroMoment n x)

theorem besselShape_lower (n : ℕ) (x : ℝ) :
    1 - x ^ 2 / (4 * ((n : ℝ) + 1)) ≤ besselShape n x := by
  apply (le_div_iff₀ (besselMoment_zero_pos n)).2
  refine le_trans ?_ (besselMoment_lower n x)
  rw [besselMoment_zero_succ]
  apply le_of_eq
  field_simp
  ring

theorem abs_besselShape_sub_one_le (n : ℕ) (x : ℝ) :
    |besselShape n x - 1| ≤ x ^ 2 / (4 * ((n : ℝ) + 1)) := by
  rw [abs_of_nonpos (sub_nonpos.mpr (besselShape_le_one n x))]
  linarith only [besselShape_lower n x]

theorem besselJ_ratio_eq_shape (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    besselJ n x / ((x / 2) ^ n / (n.factorial : ℝ)) = besselShape n x := by
  have hl : besselLeading n x ≠ 0 := by
    unfold besselLeading
    have hn : 0 < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
    exact div_ne_zero (pow_ne_zero n (div_ne_zero hx (by norm_num))) hn.ne'
  exact mul_div_cancel_left₀ _ hl

theorem besselJ_ratio_error (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    |besselJ n x / ((x / 2) ^ n / (n.factorial : ℝ)) - 1| ≤ x ^ 2 / (4 * ((n : ℝ) + 1)) := by
  rw [besselJ_ratio_eq_shape n hx]
  exact abs_besselShape_sub_one_le n x

theorem besselJ_error (n : ℕ) (x : ℝ) :
    |besselJ n x - besselLeading n x| ≤
      |besselLeading n x| * (x ^ 2 / (4 * ((n : ℝ) + 1))) := by
  rw [besselJ, ← mul_sub_one, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_besselShape_sub_one_le n x) (abs_nonneg _)

theorem besselShape_error_tendsto (R : ℝ) :
    Tendsto (fun n : ℕ => R ^ 2 / (4 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  exact (hn.const_mul_atTop (by norm_num : (0 : ℝ) < 4)).const_div_atTop _

theorem besselShape_tendsto (x : ℝ) : Tendsto (fun n => besselShape n x) atTop (𝓝 1) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq]
  exact squeeze_zero (fun _ => abs_nonneg _) (fun n => abs_besselShape_sub_one_le n x)
    (besselShape_error_tendsto x)

theorem besselJ_ratio_tendsto {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => besselJ n x / ((x / 2) ^ n / (n.factorial : ℝ))) atTop (𝓝 1) := by
  simp_rw [besselJ_ratio_eq_shape _ hx.ne']
  exact besselShape_tendsto x

theorem besselShape_uniform (R : ℝ) :
    TendstoUniformlyOn besselShape (fun _ => 1) atTop (Icc (-R) R) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [(besselShape_error_tendsto R).eventually_lt_const hε] with n hn x hx
  rw [dist_comm, Real.dist_eq]
  exact (abs_besselShape_sub_one_le n x).trans_lt
    ((div_le_div_of_nonneg_right (sq_le_sq' hx.1 hx.2) (by positivity)).trans_lt hn)

/-- Uniform on every positive compact interval.  No lower bound on the
distance to zero is needed in the error estimate itself. -/
theorem besselJ_ratio_uniform {a : ℝ} (ha : 0 < a) (b : ℝ) :
    TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => besselJ n x / ((x / 2) ^ n / (n.factorial : ℝ)))
      (fun _ => 1) atTop (Icc a b) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (besselShape_uniform b) ε hε] with n hn x hx
  rw [besselJ_ratio_eq_shape _ (ha.trans_le hx.1).ne']
  exact hn x ⟨by linarith [hx.1, hx.2], hx.2⟩

theorem besselJ_pos_of_order (n : ℕ) {x : ℝ} (hx : 0 < x)
    (hn : x ^ 2 < 4 * ((n : ℝ) + 1)) : 0 < besselJ n x := by
  have hp : 0 < 1 - x ^ 2 / (4 * ((n : ℝ) + 1)) :=
    sub_pos.mpr ((div_lt_one (by positivity : 0 < 4 * ((n : ℝ) + 1))).mpr hn)
  apply mul_pos _ (hp.trans_le (besselShape_lower n x))
  unfold besselLeading
  have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  positivity

theorem eventually_besselJ_pos {x : ℝ} (hx : 0 < x) :
    ∀ᶠ n : ℕ in atTop, 0 < besselJ n x := by
  filter_upwards [(besselShape_error_tendsto x).eventually_lt_const zero_lt_one] with n hn
  exact besselJ_pos_of_order n hx ((div_lt_one (by positivity)).mp hn)

end FPW
