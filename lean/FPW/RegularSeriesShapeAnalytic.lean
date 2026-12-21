import FPW.RegularSeriesShape
import FPW.WallLayerKernel

/-!
# Entire lift and the two derivatives in squared distance

The bounds are uniform in the order. The normed-algebra version works
with moving curves whose squared distances belong to a Banach algebra.
-/

noncomputable section

namespace FPW.RegularSeriesShape

open FormalMultilinearSeries WallLayerKernel

def coeff (n m : ℕ) : ℂ := d n m

theorem coeff_majorized (n : ℕ) : Majorized (coeff n) :=
  ⟨1, fun m => by rw [coeff, Complex.norm_real]; exact norm_d_le n m⟩

theorem coeff_shift (n m : ℕ) :
    dCoeff (coeff n) m = -((4 * ((n : ℂ) + 1))⁻¹) * coeff (n + 1) m := by
  have h := congrArg Complex.ofReal (d_step n m)
  push_cast at h
  rw [dCoeff, coeff, h, coeff, neg_mul, inv_mul_eq_div]

theorem coeff_shift₂ (n m : ℕ) :
    dCoeff (dCoeff (coeff n)) m =
      ((4 * ((n : ℂ) + 1))⁻¹ * (4 * (((n + 1 : ℕ) : ℂ) + 1))⁻¹) * coeff (n + 2) m := by
  rw [dCoeff, coeff_shift, mul_left_comm, ← dCoeff, coeff_shift]
  ring

theorem quadratic_norm_d_le (n m : ℕ) :
    ((m : ℝ) + 1) ^ 2 * ‖d n m‖ ≤ 1 / (m.factorial : ℝ) := by
  have hf : (n.factorial : ℝ) ≤ ((m + n).factorial : ℝ) :=
    by exact_mod_cast Nat.factorial_le (Nat.le_add_left n m)
  have hp : ((m : ℝ) + 1) ^ 2 ≤ (4 : ℝ) ^ m := by
    have h : (m : ℝ) + 1 ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 m, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h _
  have hq : ((m : ℝ) + 1) ^ 2 * ‖(-1 / 4 : ℝ)‖ ^ m ≤ 1 := by
    rw [show ‖(-1 / 4 : ℝ)‖ = (4 : ℝ)⁻¹ by norm_num, inv_pow, ← div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr hp
  rw [d, norm_div, norm_mul, norm_mul, norm_pow, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _),
    ← mul_div_assoc, ← mul_assoc, div_mul_eq_div_div_swap]
  exact div_le_div_of_nonneg_right
    ((div_le_one (by positivity)).mpr ((mul_le_of_le_one_left (by positivity) hq).trans hf))
    (by positivity)

theorem quadratic_summable (n : ℕ) (r : ℝ) :
    Summable (fun m : ℕ => ((m : ℝ) + 1) ^ 2 * ‖d n m‖ * |r| ^ m) := by
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ (Real.summable_pow_div_factorial |r|)
  intro m
  exact (mul_le_mul_of_nonneg_right (quadratic_norm_d_le n m) (by positivity)).trans_eq (by ring)

section Algebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A]

def lift (n : ℕ) (z : A) : A := ofScalarsSum (coeff n) z

theorem lift_analytic (n : ℕ) (z : A) : AnalyticAt ℂ (lift n) z :=
  (coeff_majorized n).analytic z

theorem lift_hasSum (n : ℕ) (z : A) :
    HasSum (fun m : ℕ => (d n m : ℂ) • z ^ m) (lift n z) :=
  (coeff_majorized n).hasSum z

end Algebra

theorem lift_sq (n : ℕ) (r : ℝ) : lift n ((r : ℂ) ^ 2) = (besselShape n r : ℂ) := by
  apply (lift_hasSum n ((r : ℂ) ^ 2)).unique
  have h := Complex.ofRealCLM.hasSum (hasSum_besselShape n r)
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_pow,
    smul_eq_mul] using h

theorem hasSum_deriv (n : ℕ) (z : ℂ) :
    HasSum (fun m : ℕ => ((m : ℂ) + 1) * (d n (m + 1) : ℂ) * z ^ m)
      (deriv (lift n) z) :=
  scalar_sum (series_deriv (coeff_majorized n).series) z

theorem hasSum_deriv₂ (n : ℕ) (z : ℂ) :
    HasSum (fun m : ℕ => ((m : ℂ) + 1) * ((((m + 1 : ℕ) : ℂ) + 1) *
        (d n (m + 2) : ℂ)) * z ^ m) (deriv (deriv (lift n)) z) :=
  scalar_sum (series_deriv (series_deriv (coeff_majorized n).series)) z

theorem deriv_lift (n : ℕ) (z : ℂ) :
    deriv (lift n) z = -((4 * ((n : ℂ) + 1))⁻¹) * lift (n + 1) z := by
  apply (hasSum_deriv n z).unique
  refine ((lift_hasSum (n + 1) z).mul_left _).congr_fun fun m => ?_
  change dCoeff (coeff n) m * z ^ m = _ * (coeff (n + 1) m * z ^ m)
  rw [coeff_shift, ← mul_assoc]

theorem deriv₂_lift (n : ℕ) (z : ℂ) :
    deriv (deriv (lift n)) z =
      ((4 * ((n : ℂ) + 1))⁻¹ * (4 * (((n + 1 : ℕ) : ℂ) + 1))⁻¹) * lift (n + 2) z := by
  apply (hasSum_deriv₂ n z).unique
  refine ((lift_hasSum (n + 2) z).mul_left _).congr_fun fun m => ?_
  change dCoeff (dCoeff (coeff n)) m * z ^ m = _ * (coeff (n + 2) m * z ^ m)
  rw [coeff_shift₂, ← mul_assoc]

end FPW.RegularSeriesShape
