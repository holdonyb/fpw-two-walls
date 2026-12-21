import FPW.WallEndpoint
import FPW.RegularLift
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Geometric decay of powers in the endpoint algebra

At the two circular modes the remaining polynomial is absorbed by a slight
increase of the ratio. Each bounded multiplicative reading then lies
strictly inside the unit disk, even in a non-normalized algebra.
-/

noncomputable section

namespace FPW.IncidentPower

open Filter Topology Set

private theorem bracket_geometric {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) (q : ℕ) :
    Summable (fun n : ℕ => stripBracket n ^ q * t ^ n) := by
  have hnorm : ‖t‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg ht]
  have hs := (summable_pow_mul_geometric_of_norm_lt_one q hnorm).mul_left ((2 : ℝ) ^ q)
  apply Summable.of_norm_bounded_eventually hs
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hb : stripBracket n ≤ 2 * (n : ℝ) := by
    rw [stripBracket, stripFreq, Int.natAbs_natCast]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hu := stripBracket_nonneg n
  rw [Real.norm_of_nonneg (by positivity), ← mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu hb _) (by positivity)

theorem mode_bound (q : ℕ) [NeZero q] {z : ℂ} (hz : ‖z‖ < 1) {m : ℤ}
    (hm : m = 1 ∨ m = -1) : RegularLift.Decays (EndpointAlg.mode q m z) := by
  obtain ⟨δ,hδ,hδ'⟩ := exists_between hz
  have hδ₀ := (norm_nonneg z).trans_lt hδ
  have ht := div_nonneg (norm_nonneg z) hδ₀.le
  have hs := bracket_geometric ht ((div_lt_one hδ₀).mpr hδ) q
  refine ⟨EndpointAlg.factor q * ∑' n : ℕ, stripBracket n ^ q * (‖z‖ / δ) ^ n,
    δ, hδ₀.le, hδ', ?_⟩
  intro n
  have hb : stripBracket ((n : ℤ) * m) = stripBracket n := by
    rcases hm with rfl | rfl
    · rw [mul_one]
    · simp only [mul_neg, mul_one, stripBracket, stripFreq, Int.natAbs_neg]
  rw [EndpointAlg.mode_pow, EndpointAlg.norm_mode, hb, norm_pow, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (EndpointAlg.factor_pos q).le
  rw [← div_le_iff₀ (pow_pos hδ₀ n), mul_div_assoc, ← div_pow]
  exact hs.le_tsum n fun i _ => mul_nonneg
    (pow_nonneg (stripBracket_nonneg _) _) (pow_nonneg ht _)

theorem scaled_mode (q : ℕ) [NeZero q] {R : ℝ} {z : ℂ} (hz : ‖z‖ < R) {m : ℤ}
    (hm : m = 1 ∨ m = -1) :
    RegularLift.Decays ((R : ℂ)⁻¹ • EndpointAlg.mode q m z) := by
  have hR := (norm_nonneg z).trans_lt hz
  rw [Algebra.smul_def, EndpointAlg.algebraMap_eq_mode,
    EndpointAlg.mode_mul_mode, zero_add]
  exact mode_bound q (by
    rw [norm_mul, norm_inv, Complex.norm_of_nonneg hR.le, inv_mul_eq_div]
    exact (div_lt_one hR).mpr hz) hm

theorem read_lt {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A] {x : A}
    (hx : RegularLift.Decays x) (f : A →L[ℂ] ℂ) (h1 : f 1 = 1)
    (hm : ∀ a b, f (a*b) = f a * f b) : ‖f x‖ < 1 := by
  obtain ⟨C,δ,hδ,hδ',h⟩ := hx
  have ht : Tendsto (fun n : ℕ => ‖f‖ * (C * δ ^ n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hδ hδ').const_mul C).const_mul ‖f‖
  obtain ⟨n, hn⟩ := (ht.eventually_lt_const zero_lt_one).exists
  have he : f (x ^ n) = f x ^ n := by
    clear hn
    induction n with
    | zero => simpa using h1
    | succ n ih => rw [pow_succ, hm, ih, pow_succ]
  by_contra! hc
  refine (one_le_pow₀ hc (n := n)).not_gt ?_
  rw [← norm_pow, ← he]
  exact ((f.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h n) (norm_nonneg _))).trans_lt hn

theorem scaled_read_lt {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A] {x : A} {R : ℝ}
    (hR : 0 < R) (hx : RegularLift.Decays ((R : ℂ)⁻¹ • x)) (f : A →L[ℂ] ℂ)
    (h1 : f 1 = 1) (hm : ∀ a b, f (a*b) = f a * f b) : ‖f x‖ < R := by
  have h := read_lt hx f h1 hm
  rwa [map_smul, norm_smul, norm_inv, Complex.norm_of_nonneg hR.le, inv_mul_eq_div,
    div_lt_one hR] at h

end FPW.IncidentPower
