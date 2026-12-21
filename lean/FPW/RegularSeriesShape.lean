import FPW.RegularDecay
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The normalized Bessel series in the squared radius

We compare the partial sums directly to the integral definition. The derivative
of each remainder is a scalar multiple of the preceding remainder one order
higher. The mean value theorem then gives a factorial bound, uniformly for
bounded real radii, without a Taylor expansion hypothesis at the origin.
-/

noncomputable section

namespace FPW.RegularSeriesShape

open Filter Set Topology

def d (n m : ℕ) : ℝ :=
  (-1 / 4 : ℝ) ^ m * (n.factorial : ℝ) / ((m.factorial : ℝ) * ((m + n).factorial : ℝ))

theorem d_zero (n : ℕ) : d n 0 = 1 := by
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  simp [d, hf]

theorem norm_d_le (n m : ℕ) : ‖d n m‖ ≤ 1 / (m.factorial : ℝ) := by
  have hf : (n.factorial : ℝ) ≤ ((m + n).factorial : ℝ) :=
    by exact_mod_cast Nat.factorial_le (Nat.le_add_left n m)
  have h : ‖(-1 / 4 : ℝ)‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg _) (by norm_num)
  rw [d, norm_div, norm_mul, norm_mul, norm_pow, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  rw [div_mul_eq_div_div_swap]
  exact div_le_div_of_nonneg_right
    ((div_le_one (by positivity)).mpr ((mul_le_of_le_one_left (by positivity) h).trans hf))
    (by positivity)

theorem d_step (n m : ℕ) :
    ((m : ℝ) + 1) * d n (m + 1) = -(d (n + 1) m / (4 * ((n : ℝ) + 1))) := by
  rw [d, d, show m + 1 + n = m + (n + 1) by omega, Nat.factorial_succ m,
    Nat.factorial_succ n, pow_succ]
  push_cast
  field_simp

theorem summable_norm_d_pow (n : ℕ) (r : ℝ) :
    Summable (fun m : ℕ => ‖d n m * r ^ m‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (Real.summable_pow_div_factorial |r|)
  intro m
  rw [norm_mul, norm_pow, Real.norm_eq_abs r]
  exact (mul_le_mul_of_nonneg_right (norm_d_le n m) (by positivity)).trans_eq (by ring)

def taylor (n m : ℕ) (r : ℝ) : ℝ := ∑ k ∈ Finset.range m, d n k * (r ^ 2) ^ k

def remainder (n m : ℕ) (r : ℝ) : ℝ := besselShape n r - taylor n m r

theorem taylor_zero (n m : ℕ) : taylor n (m + 1) 0 = 1 := by
  rw [taylor, Finset.sum_range_succ']
  simp [d_zero]

theorem remainder_zero (n m : ℕ) : remainder n (m + 1) 0 = 0 := by
  rw [remainder, taylor_zero, besselShape_zero, sub_self]

private theorem hasDerivAt_term (n k : ℕ) (r : ℝ) :
    HasDerivAt (fun x : ℝ => d n (k + 1) * (x ^ 2) ^ (k + 1))
      (-(r / (2 * ((n : ℝ) + 1))) * (d (n + 1) k * (r ^ 2) ^ k)) r := by
  refine ((((hasDerivAt_id' r).pow 2).pow (k + 1)).const_mul (d n (k + 1))).congr_deriv ?_
  simp only [Pi.pow_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
    Nat.reduceSub, pow_one, mul_one]
  linear_combination (norm := (field_simp; ring)) 2 * (r ^ 2) ^ k * r * d_step n k

theorem hasDerivAt_taylor (n m : ℕ) (r : ℝ) :
    HasDerivAt (taylor n (m + 1)) (-(r / (2 * ((n : ℝ) + 1))) * taylor (n + 1) m r) r := by
  have h := HasDerivAt.fun_sum (u := Finset.range m)
    (A := fun (k : ℕ) (x : ℝ) => d n (k + 1) * (x ^ 2) ^ (k + 1))
    (A' := fun k => -(r / (2 * ((n : ℝ) + 1))) * (d (n + 1) k * (r ^ 2) ^ k))
    (fun k _ => hasDerivAt_term n k r)
  unfold taylor
  simp only [Finset.sum_range_succ', pow_zero, mul_one, Finset.mul_sum]
  exact h.add_const _

theorem hasDerivAt_remainder (n m : ℕ) (r : ℝ) :
    HasDerivAt (remainder n (m + 1))
      (-(r / (2 * ((n : ℝ) + 1))) * remainder (n + 1) m r) r := by
  refine ((hasDerivAt_besselShape n r).sub (hasDerivAt_taylor n m r)).congr_deriv ?_
  unfold remainder
  ring

theorem remainder_bound_nonneg (n m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    |remainder n m r| ≤ (r ^ 2) ^ m * (n.factorial : ℝ) / ((m + n).factorial : ℝ) := by
  induction m generalizing n r with
  | zero =>
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    simpa only [remainder, taylor, Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero,
      one_mul, zero_add, div_self hf] using RegularFourier.shape_abs_le_one n r
  | succ m ih =>
    rcases hr.eq_or_lt with h | h
    · subst r
      rw [remainder_zero, abs_zero]
      positivity
    have hc : Continuous (remainder n (m + 1)) :=
      continuous_iff_continuousAt.mpr fun x => (hasDerivAt_remainder n m x).continuousAt
    obtain ⟨x, hx, hd⟩ := exists_hasDerivAt_eq_slope (remainder n (m + 1))
      (fun x => -(x / (2 * ((n : ℝ) + 1))) * remainder (n + 1) m x) h hc.continuousOn
      (fun y _ => hasDerivAt_remainder n m y)
    rw [remainder_zero, sub_zero, sub_zero, eq_div_iff h.ne'] at hd
    have hx₀ := hx.1
    have h₁ : |-(x / (2 * ((n : ℝ) + 1)))| ≤ r / ((n : ℝ) + 1) := by
      rw [abs_neg, abs_of_pos (by positivity)]
      field_simp
      linarith [hx.2]
    have h₂ : |remainder (n + 1) m x| ≤
        (r ^ 2) ^ m * ((n + 1).factorial : ℝ) / ((m + (n + 1)).factorial : ℝ) :=
      (ih (n + 1) hx₀.le).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (sq_nonneg x) (pow_le_pow_left₀ hx₀.le hx.2.le 2) m)
          (by positivity)) (by positivity))
    rw [← hd, abs_mul, abs_mul, abs_of_pos h]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)) hr).trans_eq ?_
    rw [show m + 1 + n = m + (n + 1) by omega, Nat.factorial_succ n, pow_succ]
    push_cast
    field_simp
    ring

theorem remainder_bound (n m : ℕ) (r : ℝ) :
    |remainder n m r| ≤ (r ^ 2) ^ m * (n.factorial : ℝ) / ((m + n).factorial : ℝ) := by
  have he : besselShape n |r| = besselShape n r := by
    rcases le_total 0 r with h | h
    · rw [abs_of_nonneg h]
    simp [besselShape, besselMoment, abs_of_nonpos h, neg_mul, Real.cos_neg]
  simpa only [remainder, taylor, he, sq_abs] using remainder_bound_nonneg n m (abs_nonneg r)

theorem hasSum_besselShape (n : ℕ) (r : ℝ) :
    HasSum (fun m : ℕ => d n m * (r ^ 2) ^ m) (besselShape n r) := by
  rw [hasSum_iff_tendsto_nat_of_summable_norm (summable_norm_d_pow n (r ^ 2)),
    tendsto_iff_dist_tendsto_zero]
  have ht := ((Real.summable_pow_div_factorial (r ^ 2)).mul_right
    (n.factorial : ℝ)).tendsto_atTop_zero
  refine squeeze_zero (fun _ => dist_nonneg) (fun m => ?_) ht
  change dist (taylor n m r) (besselShape n r) ≤ _
  rw [dist_comm, Real.dist_eq, div_mul_eq_mul_div]
  exact (remainder_bound n m r).trans (div_le_div_of_nonneg_left (by positivity)
    (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_add_right m n)))

theorem besselShape_eq_tsum (n : ℕ) (r : ℝ) :
    besselShape n r = ∑' m : ℕ, d n m * (r ^ 2) ^ m := (hasSum_besselShape n r).tsum_eq.symm

end FPW.RegularSeriesShape
