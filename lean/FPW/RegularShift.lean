import FPW.RegularDecay
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Convergence on smaller circles is stable under shifts in angular order

We compare two distinct radii inside the ball. This absorbs the linear
factor from shifting a factorial without losing any interior point.
-/

noncomputable section

namespace FPW.RegularInput

open Set

theorem leading_mono (m : ℕ) {r b : ℝ} (hr : 0 ≤ r) (hrb : r ≤ b) :
    besselLeading m r ≤ besselLeading m b := by
  unfold besselLeading
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)

private theorem linear_geometric_bound {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m : ℕ, ((m : ℝ) + 1) * t ^ m ≤ B := by
  have hnorm : ‖t‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg ht]
  have hs : Summable (fun m : ℕ => ((m : ℝ) + 1) * t ^ m) := by
    simpa only [pow_one, add_mul, one_mul] using
      (summable_pow_mul_geometric_of_norm_lt_one 1 hnorm).add
        (summable_geometric_of_lt_one ht ht')
  exact ⟨_, tsum_nonneg (fun _ => by positivity), fun m =>
    hs.le_tsum m (fun _ _ => by positivity)⟩

theorem leading_shift_bound {b c : ℝ} (hb : 0 < b) (hbc : b < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i j : ℕ, i ≤ j + 1 → j ≤ i + 1 →
      besselLeading i b ≤ C * besselLeading j c := by
  have hc := hb.trans hbc
  obtain ⟨B,hB,h⟩ := linear_geometric_bound (by positivity : 0 ≤ b / c)
    ((div_lt_one hc).mpr hbc)
  refine ⟨1 + b + 2 * B / c, by positivity, ?_⟩
  intro i j hij hji
  have hp := RegularFourier.leading_nonneg j hc.le
  obtain he|he|he : i = j ∨ i = j + 1 ∨ j = i + 1 := by omega
  · subst i
    exact (leading_mono _ hb.le hbc.le).trans
      (le_mul_of_one_le_left hp (by linarith [show 0 ≤ 2 * B / c by positivity]))
  · subst i
    rw [besselLeading_succ]
    refine mul_le_mul ?_ (leading_mono _ hb.le hbc.le)
      (RegularFourier.leading_nonneg _ hb.le) (by positivity)
    have hu : b / (2 * ((j : ℝ) + 1)) ≤ b :=
      div_le_self hb.le (by linarith [Nat.cast_nonneg (α := ℝ) j])
    linarith [show 0 ≤ 2 * B / c by positivity]
  · subst j
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (show 2 * B / c ≤ 1 + b + 2 * B / c by linarith) hp)
    rw [RegularFourier.leading_scale i hc b, besselLeading_succ]
    have hp' := RegularFourier.leading_nonneg i hc.le
    calc
      _ = (2 * (((i : ℝ) + 1) * (b / c) ^ i) / c) *
          (c / (2 * ((i : ℝ) + 1)) * besselLeading i c) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h i) (by norm_num)) hc.le)
        (by positivity)

def Converges (R : ℝ) (u : ℤ → ℂ) (k : ℤ) : Prop :=
  ∀ b ∈ Ioo 0 R, Summable (fun n : ℤ => ‖u n‖ * besselLeading (n + k).natAbs b)

theorem Converges.shift {R : ℝ} {u : ℤ → ℂ} {k l : ℤ} (h : Converges R u k)
    (hl : k - 1 ≤ l) (hl' : l ≤ k + 1) : Converges R u l := by
  intro b hb
  obtain ⟨c,hbc,hcR⟩ := exists_between hb.2
  obtain ⟨C,hC,hc⟩ := leading_shift_bound hb.1 hbc
  apply Summable.of_nonneg_of_le (fun _ =>
    mul_nonneg (norm_nonneg _) (RegularFourier.leading_nonneg _ hb.1.le)) _
    ((h c ⟨hb.1.trans hbc, hcR⟩).mul_left C)
  intro n
  rw [mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hc _ _ (by omega) (by omega)) (norm_nonneg _)

theorem Converges.prev {R : ℝ} {u : ℤ → ℂ} {k : ℤ} (h : Converges R u k) :
    Converges R u (k - 1) := h.shift le_rfl (by omega)

theorem Converges.next {R : ℝ} {u : ℤ → ℂ} {k : ℤ} (h : Converges R u k) :
    Converges R u (k + 1) := h.shift (by omega) le_rfl

end FPW.RegularInput
