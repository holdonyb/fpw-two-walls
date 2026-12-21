import FPW.Prelude
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.MeasureTheory.Integral.CircleIntegral

noncomputable section

namespace FPW

/-- A bounded connected open domain with a regular real analytic Jordan boundary. -/
def Jordan (D : Set ℂ) : Prop :=
  IsOpen D ∧ IsConnected D ∧ Bornology.IsBounded D ∧
    ∃ c : ℝ → ℂ, Set.range c = frontier D ∧
      (∀ t, AnalyticAt ℝ c t ∧ deriv c t ≠ 0) ∧
      (∀ t u, c t = c u ↔ ∃ n : ℤ, t - u = n * (2 * Real.pi))

/-- The standard angular parametrization of a positive-radius disk meets every
boundary point and is injective modulo full turns. -/
theorem jordan_ball (x : ℂ) {r : ℝ} (hr : 0 < r) : Jordan (Metric.ball x r) := by
  refine ⟨Metric.isOpen_ball, (convex_ball x r).isConnected ⟨x, Metric.mem_ball_self hr⟩,
    Metric.isBounded_ball, circleMap x r, ?_, ?_, ?_⟩
  · rw [range_circleMap, abs_of_pos hr, frontier_ball x hr.ne']
  · intro t
    exact ⟨analyticOnNhd_circleMap x r t (Set.mem_univ _), deriv_circleMap_ne_zero hr.ne'⟩
  · intro t u
    rw [circleMap_eq_circleMap_iff x hr.ne']
    refine exists_congr fun n => ?_
    rw [← mul_assoc, ← add_mul, mul_left_inj' Complex.I_ne_zero, sub_eq_iff_eq_add']
    norm_cast

end FPW
