import FPW.Circulant
import FPW.Oscillation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# From the radial remainder to the physical ring estimate

The analytic input is a pointwise remainder estimate for positive distances
at least `4 / 5`. The summation, reflection, and conversion to the normalized
operator norm are carried out here for all positive integers `N`.
-/

noncomputable section

namespace FPW

open Finset Matrix Filter
open scoped Topology
open scoped Real

/-- The radial remainder required of the outgoing response. -/
def RingRadialRemainder (H : ℝ → ℂ) (γ : ℂ) (C : ℝ) : Prop :=
  ∀ t : ℝ, 4 / 5 ≤ t →
    ‖H t - γ * oscExp t / (√t : ℂ)‖ ≤ C / t ^ ((3 : ℝ) / 2)

theorem RingRadialRemainder.nonneg {H : ℝ → ℂ} {γ : ℂ} {C : ℝ}
    (hH : RingRadialRemainder H γ C) : 0 ≤ C := by
  have h := (norm_nonneg _).trans (hH 1 (by norm_num))
  rwa [Real.one_rpow, div_one] at h

/-- A telescoping majorant avoiding an asymptotic or infinite-series hypothesis. -/
theorem ring_remainder_step {x t : ℝ} (hx : 1 ≤ x) (ht : 4 * x / 5 ≤ t) :
    1 / t ^ ((3 : ℝ) / 2) ≤ 48 * (1 / √x - 1 / √(x + 1)) := by
  have hx' : 0 < x := by linarith
  have ht' : 0 < t := by linarith
  have he : t ^ ((3 : ℝ) / 2) = (√t) ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast ht'.le]
    norm_num
  have h₁ : 0 < √x := by positivity
  have h₂ : 0 < √(x + 1) := by positivity
  have hs := Real.sq_sqrt hx'.le
  have hs' := Real.sq_sqrt (show 0 ≤ x + 1 by positivity)
  have hdiff : 1 / √x - 1 / √(x + 1) =
      1 / (√x * √(x + 1) * (√x + √(x + 1))) := by
    field_simp
    nlinarith
  have hroot : √(x + 1) ≤ 2 * √x := by
    refine (Real.sqrt_le_left (by positivity)).mpr ?_
    rw [mul_pow, hs]
    linarith
  have hrt : √x / 2 ≤ √t := by
    refine (Real.le_sqrt (by positivity) ht'.le).mpr ?_
    rw [div_pow, hs]
    linarith
  rw [he, hdiff, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity)
    (by positivity), one_mul]
  calc
    _ ≤ √x * (2 * √x) * (3 * √x) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hroot h₁.le) (by linarith)
        (by positivity) (by positivity)
    _ = 48 * (√x / 2) ^ 3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrt _) (by positivity)

private theorem ring_remainder_point {H : ℝ → ℂ} {γ : ℂ} {C N : ℝ}
    (hH : RingRadialRemainder H γ C) (hN : 1 ≤ N) (β : ℝ) {i : ℕ}
    (hl : 1 ≤ i) (hu : (i : ℝ) ≤ N / 2) :
    ‖oscExp (β * i) * H (oscChord N i) -
      γ * (((1 / √(oscChord N i) : ℝ) : ℂ) * oscExp (oscChord N i + β * i))‖ ≤
      C * 48 * (1 / √(i : ℝ) - 1 / √((i + 1 : ℕ) : ℝ)) := by
  have hi : (1 : ℝ) ≤ i := by exact_mod_cast hl
  have ht := oscChord_lower (lt_of_lt_of_le zero_lt_one hN) hu
  have he : oscExp (β * i) * H (oscChord N i) -
      γ * (((1 / √(oscChord N i) : ℝ) : ℂ) * oscExp (oscChord N i + β * i)) =
      oscExp (β * i) * (H (oscChord N i) - γ * oscExp (oscChord N i) /
        (√(oscChord N i) : ℂ)) := by
    rw [oscExp_add, Complex.ofReal_div, Complex.ofReal_one]
    ring
  rw [he, norm_mul, norm_oscExp, one_mul, Nat.cast_add, Nat.cast_one]
  refine (hH _ (by linarith)).trans ?_
  have h := mul_le_mul_of_nonneg_left (ring_remainder_step hi ht) hH.nonneg
  rwa [← mul_div_assoc, mul_one, ← mul_assoc] at h

/-- On a half-ring the sum of the weighted errors has norm at most `48 C`. -/
theorem ring_half_remainder {H : ℝ → ℂ} {γ : ℂ} {C N : ℝ}
    (hH : RingRadialRemainder H γ C) (hN : 1 ≤ N) (β : ℝ) {n : ℕ}
    (h1 : 1 ≤ n) (hn : ∀ i : ℕ, i < n → (i : ℝ) ≤ N / 2) :
    ‖(∑ i ∈ Ico 1 n, oscExp (β * i) * H (oscChord N i)) -
      γ * ∑ i ∈ Ico 1 n, ((1 / √(oscChord N i) : ℝ) : ℂ) *
        oscExp (oscChord N i + β * i)‖ ≤ C * 48 := by
  rw [mul_sum, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ Ico 1 n, C * 48 * (1 / √(i : ℝ) - 1 / √((i + 1 : ℕ) : ℝ)) := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨hl, hu⟩ := mem_Ico.mp hi
      exact ring_remainder_point hH hN β hl (hn _ hu)
    _ ≤ _ := by
      have he := sum_Ico_sub (fun i => -(1 / √(i : ℝ))) h1
      simp only [neg_sub_neg, Nat.cast_one, Real.sqrt_one, div_one] at he
      rw [← mul_sum, he]
      have hc := hH.nonneg
      exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))

/-- Half-ring estimate for the full radial kernel and any real tilt in one period. -/
theorem ring_half_bound {H : ℝ → ℂ} {γ : ℂ} {C N β : ℝ}
    (hH : RingRadialRemainder H γ C) (hN : 1 ≤ N) (hβ : |β| ≤ 2 * π) {n : ℕ}
    (h1 : 1 ≤ n) (hn : ∀ i : ℕ, i < n → (i : ℝ) ≤ N / 2) :
    ‖∑ i ∈ Ico 1 n, oscExp (β * i) * H (oscChord N i)‖ ≤
      (C * 48 + ‖γ‖ * (12 * π + 18)) * N ^ ((1 : ℝ) / 3) := by
  let z := γ * ∑ i ∈ Ico 1 n, ((1 / √(oscChord N i) : ℝ) : ℂ) *
      oscExp (oscChord N i + β * i)
  have hmain : ‖z‖ ≤ ‖γ‖ * ((12 * π + 18) * N ^ ((1 : ℝ) / 3)) := by
    unfold z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (osc_ring_half hN hβ hn) (norm_nonneg _)
  have hc := hH.nonneg
  have hminor := ring_half_remainder hH hN β h1 hn
  have hq := Real.one_le_rpow hN (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [add_mul, mul_assoc ‖γ‖]
  refine (norm_le_norm_sub_add _ z).trans (add_le_add ?_ hmain)
  exact hminor.trans (le_mul_of_one_le_right (by positivity) hq)

/-- Chord reflection in the opposite half-circle. -/
theorem oscChord_reflect {N i : ℕ} (hN : 0 < N) (hi : i ≤ N) :
    oscChord N (N - i) = oscChord N i := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [oscChord, oscChord, Nat.cast_sub hi, sub_mul,
    show (N : ℝ) * (π / N) = π by field_simp, Real.sin_pi_sub]

/-- The reflection reverses the slope, adding a constant unit phase. It is
valid for real slopes and does not require a divisibility restriction. -/
theorem ring_reflect_sum (H : ℝ → ℂ) (β : ℝ) {N b : ℕ} (hN : 0 < N)
    (hb : b ≤ N + 1) :
    (∑ i ∈ Ico (N + 1 - b) N, oscExp (β * i) * H (oscChord N i)) =
      oscExp (β * N) * ∑ i ∈ Ico 1 b, oscExp (-β * i) * H (oscChord N i) := by
  let f (i : ℕ) := oscExp (β * i) * H (oscChord N i)
  have hr := sum_Ico_reflect f 1 hb
  rw [Nat.add_sub_cancel] at hr
  change (∑ i ∈ Ico (N + 1 - b) N, f i) = _
  rw [← hr, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨_, hu⟩ := mem_Ico.mp hi
  have hiN : i ≤ N := by omega
  unfold f
  rw [oscChord_reflect hN hiN, Nat.cast_sub hiN,
    show β * ((N : ℝ) - i) = β * N + -β * i by ring, oscExp_add, mul_assoc]

/-- Global estimate on all nonzero differences. For even N the antipodal
index is included once on the first half; the second half is open there. -/
theorem ring_full_bound {H : ℝ → ℂ} {γ : ℂ} {C β : ℝ}
    (hH : RingRadialRemainder H γ C) {N : ℕ} (hN : 0 < N) (hβ : |β| ≤ 2 * π) :
    ‖∑ i ∈ Ico 1 N, oscExp (β * i) * H (oscChord N i)‖ ≤
      2 * (C * 48 + ‖γ‖ * (12 * π + 18)) * (N : ℝ) ^ ((1 : ℝ) / 3) := by
  let a := N / 2 + 1
  let b := N + 1 - a
  have ha : 1 ≤ a := by unfold a; omega
  have haN : a ≤ N := by unfold a; omega
  have hb : 1 ≤ b := by unfold b; omega
  have hba : b ≤ a := by unfold b a; omega
  have hc : a = N + 1 - b := by unfold b; omega
  have h₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hhalf : ∀ i : ℕ, i < a → (i : ℝ) ≤ N / 2 := by
    intro i hi
    have ht : 2 * i ≤ N := by unfold a at hi; omega
    have ht' : 2 * (i : ℝ) ≤ N := by exact_mod_cast ht
    linarith
  have hL := ring_half_bound hH h₁ hβ ha hhalf
  have hR := ring_half_bound hH h₁ (show |-β| ≤ 2 * π by rwa [abs_neg]) hb
    (fun i hi => hhalf i (lt_of_lt_of_le hi hba))
  have hr := ring_reflect_sum H β hN (b := b) (by omega)
  rw [← hc] at hr
  rw [← sum_Ico_consecutive _ ha haN, hr, mul_assoc 2, two_mul]
  refine (norm_add_le _ _).trans (add_le_add hL ?_)
  rw [norm_mul, norm_oscExp, one_mul]
  exact hR

variable {N : ℕ} [NeZero N]

/-- Pass from nonzero residue classes to the interval `[1,N)` without
changing the sign or normalization of the counting-measure transform. -/
theorem microRingFourierSum_eq_Ico (H : ℝ → ℂ) (m : ZMod N) :
    microRingFourierSum H m = ∑ i ∈ Ico 1 N,
      oscExp (-(2 * π * m.val / N) * i) * H (oscChord N i) := by
  unfold microRingFourierSum
  refine sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
  · intro j hj
    exact mem_Ico.mpr ⟨Nat.one_le_iff_ne_zero.mpr
      ((ZMod.val_ne_zero j).mpr (mem_erase.mp hj).1), j.val_lt⟩
  · intro i _ j _ he
    exact ZMod.val_injective N he
  · intro i hi
    obtain ⟨hl, hu⟩ := mem_Ico.mp hi
    have hval := ZMod.val_natCast_of_lt hu
    refine ⟨(i : ZMod N), mem_erase.mpr ⟨?_, mem_univ _⟩, hval⟩
    apply (ZMod.val_ne_zero _).mp
    rw [hval]
    omega
  · intro j _
    have he : oscExp (-(2 * π * m.val / N) * j.val) =
        Complex.exp (-(2 * (π : ℂ) * Complex.I * (j.val : ℂ) * (m.val : ℂ)) / (N : ℂ)) := by
      unfold oscExp
      congr 1
      push_cast
      ring
    rw [he, oscChord, show (j.val : ℝ) * (π / N) = π * j.val / N by ring]

/-- Uniform Fourier sum bound for every discrete mode. -/
theorem microRingFourierSum_cuberoot {H : ℝ → ℂ} {γ : ℂ} {C : ℝ}
    (hH : RingRadialRemainder H γ C) (m : ZMod N) :
    ‖microRingFourierSum H m‖ ≤
      2 * (C * 48 + ‖γ‖ * (12 * π + 18)) * (N : ℝ) ^ ((1 : ℝ) / 3) := by
  have hN : 0 < N := NeZero.pos _
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hm : (m.val : ℝ) < N := by exact_mod_cast m.val_lt
  rw [microRingFourierSum_eq_Ico]
  apply ring_full_bound hH hN
  rw [abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ hN']
  exact mul_le_mul_of_nonneg_left hm.le (by positivity)

/-- The operator norm estimate in (7), with the radial input explicit. -/
theorem microRing_opNorm_cuberoot {H : ℝ → ℂ} {γ : ℂ} {C : ℝ}
    (hH : RingRadialRemainder H γ C) :
    ringL2OpNorm (microRingMatrix N H) ≤
      2 * (C * 48 + ‖γ‖ * (12 * π + 18)) * (N : ℝ) ^ ((1 : ℝ) / 3) :=
  microRing_opNorm_le H (microRingFourierSum_cuberoot hH)

/-- Matching bound in the normalized physical vector norm. -/
theorem microRing_mulVec_cuberoot {H : ℝ → ℂ} {γ : ℂ} {C : ℝ}
    (hH : RingRadialRemainder H γ C) (x : ZMod N → ℂ) :
    ringL2 (microRingMatrix N H *ᵥ x) ≤
      2 * (C * 48 + ‖γ‖ * (12 * π + 18)) * (N : ℝ) ^ ((1 : ℝ) / 3) * ringL2 x :=
  microRing_mulVec_le H x (microRingFourierSum_cuberoot hH)

/-- An eventual radial expansion suffices when the response is continuous
down to the geometric lower bound. The new constant is independent of N. -/
theorem ringRadialRemainder_of_eventually {H : ℝ → ℂ} {γ : ℂ} {C : ℝ}
    (hc : ContinuousOn H (Set.Ici (4 / 5)))
    (htail : ∀ᶠ t : ℝ in atTop,
      ‖H t - γ * oscExp t / (√t : ℂ)‖ ≤ C / t ^ ((3 : ℝ) / 2)) :
    ∃ D : ℝ, RingRadialRemainder H γ D := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp htail
  let K := Set.Icc ((4 : ℝ) / 5) T
  let F (t : ℝ) := ‖H t - γ * oscExp t / (√t : ℂ)‖ * t ^ ((3 : ℝ) / 2)
  have hH : ContinuousOn H K := hc.mono Set.Icc_subset_Ici_self
  have hnum : ContinuousOn (fun t : ℝ => γ * oscExp t) K := by
    unfold oscExp
    fun_prop
  have hden : ContinuousOn (fun t : ℝ => (√t : ℂ)) K :=
    (Complex.continuous_ofReal.comp Real.continuous_sqrt).continuousOn
  have hne (t : ℝ) (ht : t ∈ K) : (√t : ℂ) ≠ 0 := by
    have hpos : 0 < t := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4 / 5) ht.1
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
  have hF : ContinuousOn F K :=
    (hH.sub (hnum.div hden hne)).norm.mul
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 2)).continuousOn
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hF
  refine ⟨max B C, ?_⟩
  intro t ht
  have hpos : 0 < t := by linarith
  rcases le_total t T with h | h
  · refine (le_div_iff₀ (by positivity)).mpr ?_
    have hFt : F t ≤ B := hB (Set.mem_image_of_mem F (show t ∈ K from ⟨ht, h⟩))
    exact hFt.trans (le_max_left _ _)
  · exact (hT t h).trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))

/-- The same estimate after extracting the constant angular modes and
injecting them as constant output traces, both with unit norm bounds. -/
theorem microRing_interaction_cuberoot {H : ℝ → ℂ} {γ : ℂ} {C : ℝ}
    (hH : RingRadialRemainder H γ C)
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (J : X →L[ℂ] Y) (mean : X → ZMod N → ℂ) (embed : (ZMod N → ℂ) → Y)
    (hmean : ∀ x, ringL2 (mean x) ≤ ‖x‖) (hembed : ∀ y, ‖embed y‖ ≤ ringL2 y)
    (hJ : ∀ x, J x = embed (microRingMatrix N H *ᵥ mean x)) :
    ‖J‖ ≤ 2 * (C * 48 + ‖γ‖ * (12 * π + 18)) * (N : ℝ) ^ ((1 : ℝ) / 3) := by
  have hc := hH.nonneg
  refine J.opNorm_le_bound (by positivity) ?_
  intro x
  rw [hJ]
  refine (hembed _).trans ((microRing_mulVec_cuberoot hH (mean x)).trans ?_)
  exact mul_le_mul_of_nonneg_left (hmean x) (by positivity)

/-- The `N^(-1/6)` estimate for the normalized mean interaction. -/
theorem microRing_opNorm_div_sqrt {H : ℝ → ℂ} {γ : ℂ} {C : ℝ}
    (hH : RingRadialRemainder H γ C) :
    ringL2OpNorm (microRingMatrix N H) / √(N : ℝ) ≤
      2 * (C * 48 + ‖γ‖ * (12 * π + 18)) * (N : ℝ) ^ (-(1 / 6 : ℝ)) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  refine (div_le_div_of_nonneg_right (microRing_opNorm_cuberoot hH) (by positivity)).trans ?_
  rw [mul_div_assoc, Real.sqrt_eq_rpow, ← Real.rpow_sub hN,
    show (1 / 3 : ℝ) - 1 / 2 = -(1 / 6) by ring]

/-- The asymptotic condition needed for the subsequent inverse. No sequence
of test vectors or Fourier modes has to be fixed in advance. -/
theorem microRing_opNorm_eventually_small {H : ℝ → ℂ} {γ : ℂ} {C ε : ℝ}
    (hH : RingRadialRemainder H γ C) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ _hn : NeZero n,
      ringL2OpNorm (microRingMatrix n H) / √(n : ℝ) < ε := by
  let B := 2 * (C * 48 + ‖γ‖ * (12 * π + 18))
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 6 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 1 / 6)).comp
      tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => B * (n : ℝ) ^ (-(1 / 6 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hpow.const_mul B
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn hne
  exact lt_of_le_of_lt (microRing_opNorm_div_sqrt hH) hn

end FPW
