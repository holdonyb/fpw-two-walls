import FPW.BesselAsymptotic
import FPW.BesselZeros

/-!
# Strict positivity of the higher J modes at the first zero of J₁

The derivative of the scaled successor has the sign of the preceding
mode. This propagates strict positivity all the way to the endpoint.
-/

noncomputable section

namespace FPW

open Set

theorem besselJ1_pos_before_first {x : ℝ} (hx : x ∈ Ioo 0 besselJ1First) :
    0 < besselJ1 x := by
  obtain ⟨_, _, hn⟩ := besselJ1Next_spec (a := 0) le_rfl besselJ1_zero
  have hs : 0 < min x 1 := lt_min hx.1 one_pos
  have hp : 0 < besselJ1 (min x 1) := by
    rw [← besselJ_one_eq]
    exact besselJ_pos_of_order 1 hs (by
      have h : (min x 1) ^ 2 ≤ 1 := pow_le_one₀ hs.le (min_le_right _ _)
      norm_num
      linarith)
  by_contra! hh
  obtain ⟨c, hc, hz⟩ := intermediate_value_Icc' (min_le_left x 1)
    continuous_besselJ1.continuousOn (show (0 : ℝ) ∈ Icc (besselJ1 x) (besselJ1 (min x 1))
      from ⟨hh, hp.le⟩)
  exact hn c ⟨hs.trans_le hc.1, hc.2.trans_lt hx.2⟩ hz

theorem hasDerivAt_besselJ_scaled_succ (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun r => r ^ (n + 1) * besselJ (n + 1) r)
      (x ^ (n + 1) * besselJ n x) x := by
  refine (((hasDerivAt_id' x).pow (n + 1)).mul
    (hasDerivAt_besselJ_succ n hx.ne')).congr_deriv ?_
  simp only [Pi.pow_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_one]
  rw [pow_succ]
  field_simp
  ring

theorem besselJ_succ_pos (n : ℕ) {x : ℝ} (hx : 0 < x)
    (hn : ∀ r ∈ Ioo 0 x, 0 < besselJ n r) : 0 < besselJ (n + 1) x := by
  let f : ℝ → ℝ := fun r => r ^ (n + 1) * besselJ (n + 1) r
  have hf : Continuous f := (continuous_id.pow (n + 1)).mul (continuous_besselJ _)
  obtain ⟨c,hc,hd⟩ := exists_hasDerivAt_eq_slope f
    (fun r => r ^ (n + 1) * besselJ n r) hx hf.continuousOn
    (fun _ hr => hasDerivAt_besselJ_scaled_succ n hr.1)
  have hp : 0 < (f x - f 0) / (x - 0) := hd ▸ mul_pos (pow_pos hc.1 _) (hn _ hc)
  have hp' := (lt_div_iff₀ (sub_pos.mpr hx)).mp hp
  simp only [f, zero_pow (Nat.succ_ne_zero _), zero_mul, sub_zero] at hp'
  exact pos_of_mul_pos_right hp' (pow_pos hx _).le

theorem besselJ_pos_through_first {n : ℕ} (hn : 2 ≤ n)
    {x : ℝ} (hx : x ∈ Ioc 0 besselJ1First) : 0 < besselJ n x := by
  induction n, hn using Nat.le_induction generalizing x with
  | base =>
    apply besselJ_succ_pos 1 hx.1
    intro r hr
    rw [besselJ_one_eq]
    exact besselJ1_pos_before_first ⟨hr.1, hr.2.trans_le hx.2⟩
  | succ n _ ih =>
    exact besselJ_succ_pos n hx.1 (fun r hr => ih ⟨hr.1, hr.2.le.trans hx.2⟩)

theorem besselJ_pos_at_first {n : ℕ} (hn : 2 ≤ n) : 0 < besselJ n besselJ1First :=
  besselJ_pos_through_first hn ⟨besselJ1_first_two.1, le_rfl⟩

theorem besselJ0_neg_at_first : besselJ0 besselJ1First < 0 := by
  have h := besselJ_pos_at_first (n := 2) le_rfl
  rw [show (2 : ℕ) = 0 + 2 from rfl, besselJ_rec 0 besselJ1_first_two.1.ne',
    Nat.zero_add, besselJ_one_eq, besselJ1_first_two.2.2.1, mul_zero, zero_sub,
    besselJ_zero_eq, neg_pos] at h
  exact h

end FPW
