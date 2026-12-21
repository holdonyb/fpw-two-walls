import FPW.Focus
import FPW.BesselWave
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Three angular means in the microdisk construction

The fast phases are estimated directly on the sampling grid. A short
interval around each stationary point is estimated by its length and
each complementary arc by the monotone difference bound. No band limit on
the sampled functions is required.
-/

noncomputable section

namespace FPW

open Finset
open scoped Real ComplexConjugate

private theorem focus_osc_neg (t : ℝ) : oscExp (-t) = conj (oscExp t) := by
  unfold oscExp
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  congr 1
  ring

private theorem focus_sum_neg (φ : ℕ → ℝ) (m n : ℕ) :
    ‖∑ i ∈ Ico m n, oscExp (-(φ i))‖ = ‖∑ i ∈ Ico m n, oscExp (φ i)‖ := by
  simp only [focus_osc_neg, ← map_sum, Complex.norm_conj]

private theorem focus_monotone_cut (u : ℕ → ℝ) (t : ℝ) {m n : ℕ} (hmn : m ≤ n)
    (hinc : ∀ i, m ≤ i → i + 1 < n → u i ≤ u (i + 1)) :
    ∃ c, m ≤ c ∧ c ≤ n ∧
      (∀ i, m ≤ i → i < c → u i ≤ t) ∧ (∀ i, c ≤ i → i < n → t ≤ u i) := by
  obtain ⟨c, hmc, hcn, hl, hr⟩ := osc_cut (fun i => -u i) (-t) hmn
    (fun i hi hj => neg_le_neg (hinc i hi hj))
  exact ⟨c, hmc, hcn, fun i hi hj => neg_le_neg_iff.mp (hl i hi hj),
    fun i hi hj => (neg_lt_neg_iff.mp (hr i hi hj)).le⟩

private theorem focus_short_arc (φ u : ℕ → ℝ) {N : ℝ} {m n : ℕ}
    (hN : 1 ≤ N) (hmn : m ≤ n)
    (hu : ∀ i, m ≤ i → i < n → -(π / (2 * √N)) ≤ u i ∧ u i ≤ π / (2 * √N))
    (hgap : ∀ i, m ≤ i → i + 1 < n → 2 * π / N ≤ u i - u (i + 1)) :
    ‖∑ i ∈ Ico m n, oscExp (φ i)‖ ≤ 2 * √N := by
  have hN' : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hs := Real.one_le_sqrt.mpr hN
  refine (osc_length_bound φ m n).trans ((osc_bad_count u hmn (by positivity :
    0 < π / (2 * √N)) (by positivity : 0 < 2 * π / N) hu hgap).trans ?_)
  have he : 2 * (π / (2 * √N)) / (2 * π / N) = √N / 2 := by
    field_simp
    nlinarith [Real.sq_sqrt hN'.le]
  rw [he]
  linarith

private theorem focus_modulation_bounds {N c t : ℝ} (hN : 1 ≤ N)
    (hc : 4 / 5 ≤ c) (hc' : c ≤ 4 * π / 5) (hl : π / (2 * √N) ≤ t)
    (hu : t ≤ π / 2) :
    1 / (2 * √N) ≤ c * Real.sin t ∧ c * Real.sin t ≤ 2 * π - 1 / (2 * √N) := by
  have hN' : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hpos : 0 < c := by linarith
  have ht : 0 ≤ t := le_trans (by positivity) hl
  constructor
  · have hsin : 1 / √N ≤ Real.sin t := by
      calc
        _ = 2 / π * (π / (2 * √N)) := by field_simp
        _ ≤ 2 / π * t := mul_le_mul_of_nonneg_left hl (by positivity)
        _ ≤ _ := Real.mul_le_sin ht hu
    calc
      _ = 1 / 2 * (1 / √N) := by ring
      _ ≤ _ := mul_le_mul (by linarith) hsin (by positivity) hpos.le
  · have hle := mul_le_mul_of_nonneg_left (Real.sin_le_one t) hpos.le
    have hh := Real.one_le_sqrt.mpr hN
    have hx : 1 / (2 * √N) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith [Real.two_le_pi]

private theorem focus_quarter_up (φ u : ℕ → ℝ) {N c : ℝ} {m n : ℕ}
    (hN : 1 ≤ N) (hc : 4 / 5 ≤ c) (hc' : c ≤ 4 * π / 5) (hmn : m ≤ n)
    (hu : ∀ i, m ≤ i → i < n → 0 ≤ u i ∧ u i ≤ π / 2)
    (hgap : ∀ i, 2 * π / N ≤ u (i + 1) - u i)
    (hd : ∀ i, φ (i + 1) - φ i = -(c * Real.sin (u i))) :
    ‖∑ i ∈ Ico m n, oscExp (φ i)‖ ≤ (6 * π + 2) * √N := by
  have hN' : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hg : 0 < 2 * π / N := by positivity
  have hinc (i : ℕ) : u i ≤ u (i + 1) := by linarith [hgap i]
  obtain ⟨a, hma, han, hl, hr⟩ := focus_monotone_cut u (π / (2 * √N)) hmn
    (fun i _ _ => hinc i)
  have hbad : ‖∑ i ∈ Ico m a, oscExp (φ i)‖ ≤ 2 * √N := by
    refine focus_short_arc φ (fun i => -u i) hN hma ?_ ?_
    · intro i hi hj
      have h₁ := (hu i hi (by omega)).1
      exact ⟨neg_le_neg (hl i hi hj), (neg_nonpos.mpr h₁).trans (by positivity)⟩
    · intro i _ _
      rw [neg_sub_neg]
      exact hgap i
  have hgood : ‖∑ i ∈ Ico a n, oscExp (φ i)‖ ≤ 3 * (π / (1 / (2 * √N))) := by
    refine osc_first_difference_lift φ (fun i => -(c * Real.sin (u i)) + 2 * π)
      han (by positivity) ?_ ?_ ?_
    · intro i _ _
      rw [oscExp_add_period, ← hd, ← oscExp_add, sub_add_cancel]
    · intro i hi hj
      obtain ⟨h₁, h₂⟩ := focus_modulation_bounds hN hc hc' (hr i hi hj)
        (hu i (by omega) hj).2
      constructor <;> linarith
    · intro i hi hj
      have hs := Real.sin_le_sin_of_le_of_le_pi_div_two
        ((neg_nonpos.mpr Real.pi_div_two_pos.le).trans (hu i (by omega) (by omega)).1)
        (hu (i + 1) (by omega) hj).2 (hinc i)
      exact add_le_add_left (neg_le_neg (mul_le_mul_of_nonneg_left hs (by linarith))) _
  rw [← sum_Ico_consecutive (fun i => oscExp (φ i)) hma han]
  refine (norm_add_le _ _).trans ((add_le_add hbad hgood).trans ?_)
  exact le_of_eq (by rw [one_div, div_inv_eq_mul]; ring)

private theorem focus_quarter_down (φ u : ℕ → ℝ) {N c : ℝ} {m n : ℕ}
    (hN : 1 ≤ N) (hc : 4 / 5 ≤ c) (hc' : c ≤ 4 * π / 5) (hmn : m ≤ n)
    (hu : ∀ i, m ≤ i → i < n → 0 ≤ u i ∧ u i ≤ π / 2)
    (hgap : ∀ i, 2 * π / N ≤ u i - u (i + 1))
    (hd : ∀ i, φ (i + 1) - φ i = c * Real.sin (u i)) :
    ‖∑ i ∈ Ico m n, oscExp (φ i)‖ ≤ (6 * π + 2) * √N := by
  have hN' : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hg : 0 < 2 * π / N := by positivity
  have hdec (i : ℕ) : u (i + 1) ≤ u i := by linarith [hgap i]
  obtain ⟨a, hma, han, hl, hr⟩ := osc_cut u (π / (2 * √N)) hmn
    (fun i _ _ => hdec i)
  have hbad : ‖∑ i ∈ Ico a n, oscExp (φ i)‖ ≤ 2 * √N := by
    refine focus_short_arc φ u hN han ?_ (fun i _ _ => hgap i)
    exact fun i hi hj => ⟨(neg_nonpos.mpr (by positivity)).trans
      (hu i (by omega) hj).1, (hr i hi hj).le⟩
  have hgood : ‖∑ i ∈ Ico m a, oscExp (φ i)‖ ≤ 3 * (π / (1 / (2 * √N))) := by
    refine osc_first_difference φ hma (by positivity) ?_ ?_
    · intro i hi hj
      rw [hd]
      exact focus_modulation_bounds hN hc hc' (hl i hi hj) (hu i hi (by omega)).2
    · intro i hi hj
      have hs := Real.sin_le_sin_of_le_of_le_pi_div_two
        ((neg_nonpos.mpr Real.pi_div_two_pos.le).trans (hu (i + 1) (by omega) (by omega)).1)
        (hu i hi (by omega)).2 (hdec i)
      rw [hd (i + 1), hd i]
      exact mul_le_mul_of_nonneg_left hs (by linarith)
  rw [← sum_Ico_consecutive (fun i => oscExp (φ i)) hma han]
  refine (norm_add_le _ _).trans ((add_le_add hgood hbad).trans ?_)
  exact le_of_eq (by rw [one_div, div_inv_eq_mul]; ring)

private theorem focus_four_arcs (φ u : ℕ → ℝ) {N c : ℝ} {n : ℕ}
    (hN : 1 ≤ N) (hc : 4 / 5 ≤ c) (hc' : c ≤ 4 * π / 5)
    (hu : ∀ i, i < n → 0 ≤ u i ∧ u i ≤ 2 * π)
    (hgap : ∀ i, 2 * π / N ≤ u (i + 1) - u i)
    (hd : ∀ i, φ (i + 1) - φ i = -(c * Real.sin (u i))) :
    ‖∑ i ∈ range n, oscExp (φ i)‖ ≤ 4 * (6 * π + 2) * √N := by
  have hN' : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hg : 0 < 2 * π / N := by positivity
  have hinc (i : ℕ) : u i ≤ u (i + 1) := by linarith [hgap i]
  obtain ⟨a, h0a, han, hL, hR⟩ := focus_monotone_cut u (π / 2)
    (Nat.zero_le n) (fun i _ _ => hinc i)
  obtain ⟨b, hab, hbn, hM, hS⟩ := focus_monotone_cut u π han (fun i _ _ => hinc i)
  obtain ⟨d, hbd, hdn, hT, hU⟩ := focus_monotone_cut u (3 * π / 2) hbn (fun i _ _ => hinc i)
  have h₁ : ‖∑ i ∈ Ico 0 a, oscExp (φ i)‖ ≤ (6 * π + 2) * √N :=
    focus_quarter_up φ u hN hc hc' h0a
      (fun i hi hj => ⟨(hu i (by omega)).1, hL i hi hj⟩) hgap hd
  have h₂ : ‖∑ i ∈ Ico a b, oscExp (φ i)‖ ≤ (6 * π + 2) * √N := by
    rw [← focus_sum_neg]
    refine focus_quarter_down (fun i => -φ i) (fun i => π - u i) hN hc hc' hab ?_ ?_ ?_
    · intro i hi hj
      constructor <;> linarith [hR i hi (by omega), hM i hi hj]
    · intro i
      linarith [hgap i]
    · intro i
      rw [Real.sin_pi_sub]
      linarith [hd i]
  have h₃ : ‖∑ i ∈ Ico b d, oscExp (φ i)‖ ≤ (6 * π + 2) * √N := by
    rw [← focus_sum_neg]
    refine focus_quarter_up (fun i => -φ i) (fun i => u i - π) hN hc hc' hbd ?_ ?_ ?_
    · intro i hi hj
      constructor <;> linarith [hS i hi (by omega), hT i hi hj]
    · intro i
      linarith [hgap i]
    · intro i
      rw [Real.sin_sub_pi]
      linarith [hd i]
  have h₄ : ‖∑ i ∈ Ico d n, oscExp (φ i)‖ ≤ (6 * π + 2) * √N := by
    refine focus_quarter_down φ (fun i => 2 * π - u i) hN hc hc' hdn ?_ ?_ ?_
    · intro i hi hj
      constructor <;> linarith [hU i hi hj, (hu i hj).2]
    · intro i
      linarith [hgap i]
    · intro i
      rw [Real.sin_two_pi_sub]
      linarith [hd i]
  rw [range_eq_Ico, ← sum_Ico_consecutive (fun i => oscExp (φ i)) h0a han,
    ← sum_Ico_consecutive (fun i => oscExp (φ i)) hab hbn,
    ← sum_Ico_consecutive (fun i => oscExp (φ i)) hbd hdn]
  refine (norm_add_le _ _).trans ((add_le_add h₁ ((norm_add_le _ _).trans
    (add_le_add h₂ ((norm_add_le _ _).trans (add_le_add h₃ h₄))))).trans ?_)
  exact le_of_eq (by ring)

/-- Uniformity in the partial-sum endpoint permits bounded-variation amplitudes.
Both rapid phases occur with real frequencies `q = 1` and `q = 2`. -/
theorem focus_cos_prefix {N q : ℝ} {n : ℕ} (hN : 2 ≤ N)
    (hq : 1 ≤ q) (hq' : q ≤ 2) (hn : (n : ℝ) ≤ N) :
    ‖∑ i ∈ range n, oscExp (q * (N / 5 * Real.cos (2 * π * i / N)))‖ ≤
      4 * (6 * π + 2) * √N := by
  have hN' : 0 < N := by linarith
  have hq₀ : 0 < q := by linarith
  have hsin : 2 / N ≤ Real.sin (π / N) := by
    refine le_trans ?_ (Real.mul_le_sin (by positivity) ?_)
    · exact le_of_eq (by field_simp)
    · rw [div_le_div_iff₀ hN' (by norm_num)]
      nlinarith [Real.pi_pos]
  let c := 2 * q * N / 5 * Real.sin (π / N)
  have hc : 4 / 5 ≤ c := by
    calc
      _ ≤ 2 * q * N / 5 * (2 / N) := by field_simp; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hsin (by positivity)
  have hc' : c ≤ 4 * π / 5 := by
    calc
      _ ≤ 2 * q * N / 5 * (π / N) := mul_le_mul_of_nonneg_left
        (Real.sin_le (by positivity)) (by positivity)
      _ ≤ _ := by field_simp; nlinarith [Real.pi_pos]
  let u (i : ℕ) := (2 * π * i + π) / N
  refine focus_four_arcs (fun i => q * (N / 5 * Real.cos (2 * π * i / N))) u
    (by linarith : 1 ≤ N) hc hc' ?_ ?_ ?_
  · intro i hi
    have hlt : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
    unfold u
    refine ⟨by positivity, (div_le_iff₀ hN').mpr ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left (hlt.trans hn) Real.pi_pos.le, Real.pi_pos]
  · intro i
    unfold u
    rw [Nat.cast_add, Nat.cast_one]
    exact le_of_eq (by ring)
  · intro i
    rw [Nat.cast_add, Nat.cast_one, ← mul_sub, ← mul_sub, Real.cos_sub_cos,
      show (2 * π * ((i : ℝ) + 1) / N + 2 * π * i / N) / 2 = u i by unfold u; ring,
      show (2 * π * ((i : ℝ) + 1) / N - 2 * π * i / N) / 2 = π / N by ring]
    unfold c
    ring

/-- The slow factors in the three summands share a Lipschitz estimate. -/
def focusAmplitude (a : ℝ) (X : ℂ) (t : ℝ) : ℂ :=
  oscExp (a * t) * planeWave 1 (-oscExp t) X

@[simp] theorem norm_focusAmplitude (a : ℝ) (X : ℂ) (t : ℝ) :
    ‖focusAmplitude a X t‖ = 1 := by
  simp [focusAmplitude]

theorem focus_osc_lipschitz (t u : ℝ) : ‖oscExp t - oscExp u‖ ≤ |t - u| := by
  have he : oscExp t - oscExp u = (oscExp (t - u) - 1) * oscExp u := by
    rw [sub_mul, one_mul, ← oscExp_add, sub_add_cancel]
  rw [he, norm_mul, norm_oscExp, mul_one, oscExp, mul_comm _ Complex.I,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_of_pos
      (by norm_num : (0 : ℝ) < 2)]
  refine (mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact le_of_eq (by ring)

theorem focus_plane_lipschitz (t u : ℝ) (X : ℂ) :
    ‖planeWave 1 (-oscExp t) X - planeWave 1 (-oscExp u) X‖ ≤ |t - u| * ‖X‖ := by
  have h (v : ℝ) : planeWave 1 (-oscExp v) X = oscExp ((star (-oscExp v) * X).re) := by
    unfold planeWave oscExp
    rw [one_mul, mul_comm Complex.I]
  rw [h, h]
  refine (focus_osc_lipschitz _ _).trans ?_
  rw [← Complex.sub_re, ← sub_mul, ← star_sub, neg_sub_neg]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_star, norm_sub_rev (oscExp u)]
  exact mul_le_mul_of_nonneg_right (focus_osc_lipschitz t u) (norm_nonneg _)

theorem focusAmplitude_lipschitz {R a : ℝ} {X : ℂ} (ha : |a| ≤ 1) (hX : ‖X‖ ≤ R)
    (t u : ℝ) : ‖focusAmplitude a X t - focusAmplitude a X u‖ ≤ (1 + R) * |t - u| := by
  let v (s : ℝ) := planeWave 1 (-oscExp s) X
  have he : focusAmplitude a X t - focusAmplitude a X u =
      (oscExp (a * t) - oscExp (a * u)) * v t + oscExp (a * u) * (v t - v u) := by
    unfold focusAmplitude v
    ring
  have hv : ‖v t‖ = 1 := norm_planeWave _ _ _
  have ha' : ‖oscExp (a * t) - oscExp (a * u)‖ ≤ |t - u| := by
    refine (focus_osc_lipschitz _ _).trans ?_
    rw [← mul_sub, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) ha
  have hb : ‖v t - v u‖ ≤ |t - u| * R :=
    (focus_plane_lipschitz t u X).trans (mul_le_mul_of_nonneg_left hX (abs_nonneg _))
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, hv, norm_oscExp, mul_one, one_mul]
  exact (add_le_add ha' hb).trans (le_of_eq (by ring))

/-- A discrete integration-by-parts bound for complex-valued amplitudes. -/
theorem focus_amplitude_sum (a f : ℕ → ℂ) {n : ℕ} {L B : ℝ} (hL : 0 ≤ L)
    (ha : ‖a n‖ = 1) (hstep : ∀ i, i < n → ‖a (i + 1) - a i‖ ≤ L)
    (hh : ∀ j, j ≤ n → ‖∑ i ∈ range j, f i‖ ≤ B) :
    ‖∑ i ∈ range n, a i * f i‖ ≤ (1 + n * L) * B := by
  let z (j : ℕ) := ∑ i ∈ range j, f i
  have he : (∑ i ∈ range n, a i * f i) =
      a n * z n - ∑ i ∈ range n, (a (i + 1) - a i) * z (i + 1) := by
    have hz : z 0 = 0 := by simp [z]
    have ht := sum_range_sub (fun i => a i * z i) n
    rw [hz, mul_zero, sub_zero] at ht
    rw [← ht, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hs : z (i + 1) = z i + f i := sum_range_succ _ _
    rw [hs]
    ring
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  have hb : ‖a n * z n‖ ≤ B := by
    rw [norm_mul, ha, one_mul]
    exact hh n le_rfl
  have hd : ‖∑ i ∈ range n, (a (i + 1) - a i) * z (i + 1)‖ ≤ n * (L * B) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ range n, L * B := by
        refine sum_le_sum fun i hi => ?_
        rw [norm_mul]
        exact mul_le_mul (hstep i (mem_range.mp hi)) (hh _ (mem_range.mp hi)) (norm_nonneg _) hL
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  exact (add_le_add hb hd).trans (le_of_eq (by ring))

/-- One constant for all three normalized angular means on `‖X‖ ≤ R`. -/
def focusAngularConstant (R : ℝ) : ℝ :=
  4 * (6 * π + 2) * (1 + 2 * π * (1 + R))

theorem focusAngularConstant_nonneg {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ focusAngularConstant R := by
  unfold focusAngularConstant
  positivity

private theorem focusRate_sqrt (N : ℕ) : focusAngularRate N = (√(N : ℝ))⁻¹ := by
  rw [focusAngularRate, Real.rpow_neg (Nat.cast_nonneg _), Real.sqrt_eq_rpow]

private theorem focus_grid_step (N : ℕ) (i : ℕ) :
    2 * π * ((i + 1 : ℕ) : ℝ) / N - 2 * π * i / N = 2 * π / N := by
  rw [Nat.cast_add, Nat.cast_one]
  ring

/-- Both sampled fast phases, uniformly for observations in a fixed disk. -/
theorem focus_fast_grid_bound {N : ℕ} {R q a : ℝ} {X : ℂ}
    (hN : 2 ≤ N) (hX : ‖X‖ ≤ R) (hq : 1 ≤ q) (hq' : q ≤ 2) (ha : |a| ≤ 1) :
    ‖(N : ℂ)⁻¹ * ∑ j : Fin N,
      focusAmplitude a X (ringAngle j) * oscExp (q * ringPhase j)‖ ≤
      focusAngularConstant R * focusAngularRate N := by
  have hR := (norm_nonneg X).trans hX
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0 : ℝ) < N := by linarith
  let A (i : ℕ) := focusAmplitude a X (2 * π * i / N)
  let F (i : ℕ) := oscExp (q * ((N : ℝ) / 5 * Real.cos (2 * π * i / N)))
  have he : (∑ j : Fin N, focusAmplitude a X (ringAngle j) * oscExp (q * ringPhase j)) =
      ∑ i ∈ range N, A i * F i := Fin.sum_univ_eq_sum_range (fun i => A i * F i) N
  have hh (i : ℕ) (hi : i ≤ N) : ‖∑ j ∈ range i, F j‖ ≤ 4 * (6 * π + 2) * √(N : ℝ) :=
    focus_cos_prefix hN' hq hq' (Nat.cast_le.mpr hi)
  have hs (i : ℕ) (_hi : i < N) : ‖A (i + 1) - A i‖ ≤
      (1 + R) * (2 * π / N) := by
    refine (focusAmplitude_lipschitz ha hX _ _).trans ?_
    rw [focus_grid_step, abs_of_pos (by positivity)]
  have hsum := focus_amplitude_sum A F (by positivity) (norm_focusAmplitude _ _ _) hs hh
  rw [he, norm_mul, norm_inv, Complex.norm_natCast, focusRate_sqrt]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (N : ℝ)⁻¹)).trans ?_
  unfold focusAngularConstant
  refine le_of_eq ?_
  have h₁ : (N : ℝ) * ((1 + R) * (2 * π / N)) = 2 * π * (1 + R) := by field_simp
  rw [h₁]
  have h₂ : (N : ℝ)⁻¹ * √(N : ℝ) = (√(N : ℝ))⁻¹ := by
    field_simp
    exact Real.sq_sqrt hp.le
  rw [← h₂]
  ring

theorem focusFastOne_bound {N : ℕ} {R : ℝ} {X : ℂ} (hN : 2 ≤ N) (hX : ‖X‖ ≤ R) :
    ‖focusFastOne (fun j : Fin N => focusKernel j X)‖ ≤
      focusAngularConstant R * focusAngularRate N := by
  have h := focus_fast_grid_bound (q := 1) (a := 0) hN hX le_rfl (by norm_num) (by norm_num)
  have he : oscExp 0 = 1 := by simp [oscExp]
  simpa only [focusAmplitude, zero_mul, he, one_mul, focusFastOne, focusMean, smul_eq_mul,
    focusKernel, mul_comm (oscExp (ringPhase _))] using h

theorem focusFastTwo_bound {N : ℕ} {R : ℝ} {X : ℂ} (hN : 2 ≤ N) (hX : ‖X‖ ≤ R) :
    ‖focusFastTwo (fun j : Fin N => focusKernel j X)‖ ≤
      focusAngularConstant R * focusAngularRate N := by
  have h := focus_fast_grid_bound (q := 2) (a := -1) hN hX (by norm_num) le_rfl (by norm_num)
  unfold focusFastTwo focusMean
  simp only [smul_eq_mul]
  refine le_trans (le_of_eq ?_) h
  congr 2
  refine sum_congr rfl fun i _ => ?_
  rw [focusAmplitude, neg_one_mul, focusKernel]
  ring

private theorem focus_cell_error (f : ℝ → ℂ) {L : ℝ} (hf : Continuous f)
    (hL : 0 ≤ L) (hlip : ∀ t u, ‖f t - f u‖ ≤ L * |t - u|) {a b : ℝ} (hab : a ≤ b) :
    ‖((b - a : ℝ) : ℂ) * f a - ∫ t in a..b, f t‖ ≤ L * (b - a) * (b - a) := by
  have he : ((b - a : ℝ) : ℂ) * f a - (∫ t in a..b, f t) =
      ∫ t in a..b, f a - f t := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _),
      intervalIntegral.integral_const, Complex.real_smul]
  rw [he]
  have hbound (t : ℝ) (ht : t ∈ Set.uIoc a b) : ‖f a - f t‖ ≤ L * (b - a) := by
    rw [Set.uIoc_of_le hab] at ht
    refine (hlip a t).trans (mul_le_mul_of_nonneg_left ?_ hL)
    rw [abs_of_nonpos (sub_nonpos.mpr ht.1.le)]
    linarith [ht.2]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at h

/-- First-order error bound for the left grid on one complete period. -/
theorem focus_grid_integral_bound (f : ℝ → ℂ) {L : ℝ} {N : ℕ} (hN : 0 < N)
    (hf : Continuous f) (hL : 0 ≤ L) (hlip : ∀ t u, ‖f t - f u‖ ≤ L * |t - u|) :
    ‖(N : ℂ)⁻¹ * (∑ j : Fin N, f (ringAngle j)) -
      (∫ t in (0 : ℝ)..2 * π, f t) / ((2 * π : ℝ) : ℂ)‖ ≤ 2 * π * L / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  let d := 2 * π / (N : ℝ)
  let x (i : ℕ) := 2 * π * i / N
  have hd : 0 < d := by unfold d; positivity
  have hx (i : ℕ) : x (i + 1) - x i = d := focus_grid_step N i
  have h0 : x 0 = 0 := by simp [x]
  have h1 : x N = 2 * π := by unfold x; field_simp
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := x) (n := N)
    (f := f) (μ := MeasureTheory.volume) (fun _ _ => hf.intervalIntegrable _ _)
  rw [h0, h1] at hsum
  have hlocal (i : ℕ) :
      ‖(d : ℂ) * f (x i) - ∫ t in x i..x (i + 1), f t‖ ≤ L * d * d := by
    rw [← hx i]
    exact focus_cell_error f hf hL hlip (by linarith [hx i])
  have htotal : ‖(d : ℂ) * (∑ i ∈ range N, f (x i)) -
      (∫ t in (0 : ℝ)..2 * π, f t)‖ ≤ (N : ℝ) * (L * d * d) := by
    rw [← hsum, mul_sum, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ range N, L * d * d := sum_le_sum (fun i _ => hlocal i)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  have hfin : (∑ j : Fin N, f (ringAngle j)) = ∑ i ∈ range N, f (x i) :=
    Fin.sum_univ_eq_sum_range (fun i => f (x i)) N
  have he (z w : ℂ) : (N : ℂ)⁻¹ * z - w / ((2 * π : ℝ) : ℂ) =
      ((d : ℂ) * z - w) / ((2 * π : ℝ) : ℂ) := by
    unfold d
    rw [Complex.ofReal_div, Complex.ofReal_natCast]
    have hp : ((2 * π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    field_simp
  rw [hfin, he, norm_div, Complex.norm_of_nonneg (by positivity : 0 ≤ 2 * π)]
  refine (div_le_div_of_nonneg_right htotal (by positivity)).trans ?_
  unfold d
  exact le_of_eq (by field_simp)

/-- The slow summand has an O(1/N) error before identifying its integral. -/
theorem focusSlow_integral_sharp {N : ℕ} {R : ℝ} {X : ℂ} (hN : 0 < N) (hX : ‖X‖ ≤ R) :
    ‖focusSlow (fun j : Fin N => focusKernel j X) -
      (∫ t in (0 : ℝ)..2 * π, oscExp t * planeWave 1 (-oscExp t) X) /
        ((2 * π : ℝ) : ℂ)‖ ≤ 2 * π * (1 + R) / N := by
  have hR := (norm_nonneg X).trans hX
  have hc : Continuous (focusAmplitude 1 X) := by
    unfold focusAmplitude planeWave oscExp
    fun_prop
  have h := focus_grid_integral_bound (focusAmplitude 1 X) hN hc
    (by positivity : 0 ≤ 1 + R) (focusAmplitude_lipschitz (by norm_num) hX)
  simpa only [focusAmplitude, one_mul, focusSlow, focusMean, smul_eq_mul, focusKernel] using h

theorem focusSlow_integral_bound {N : ℕ} {R : ℝ} {X : ℂ} (hN : 0 < N) (hX : ‖X‖ ≤ R) :
    ‖focusSlow (fun j : Fin N => focusKernel j X) -
      (∫ t in (0 : ℝ)..2 * π, oscExp t * planeWave 1 (-oscExp t) X) /
        ((2 * π : ℝ) : ℂ)‖ ≤ focusAngularConstant R * focusAngularRate N := by
  have hR := (norm_nonneg X).trans hX
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN₀ : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : √(N : ℝ) ≤ N := (Real.sqrt_le_left hN₀.le).mpr (by nlinarith)
  have hc : 2 * π * (1 + R) ≤ focusAngularConstant R := by
    unfold focusAngularConstant
    refine le_trans (by linarith : 2 * π * (1 + R) ≤ 1 + 2 * π * (1 + R)) ?_
    exact le_mul_of_one_le_left (by positivity) (by linarith [Real.pi_pos])
  rw [focusRate_sqrt, ← div_eq_mul_inv]
  refine (focusSlow_integral_sharp hN hX).trans ?_
  exact div_le_div₀ (focusAngularConstant_nonneg hR) hc (by positivity) hs

/-- The slow angular mode has the negative imaginary phase required before
demodulation. This includes the observation at the origin. -/
theorem focusSlow_bound {N : ℕ} {R : ℝ} {X : ℂ} (hN : 0 < N) (hX : ‖X‖ ≤ R) :
    ‖focusSlow (fun j : Fin N => focusKernel j X) - (-Complex.I) • besselV0 X‖ ≤
      focusAngularConstant R * focusAngularRate N := by
  rw [smul_eq_mul, ← besselV0_jacobi]
  exact focusSlow_integral_bound hN hX

/-- The only remaining input to the pointwise focusing estimate is the
scattering error, before multiplying by the inverse normalizing scalar. -/
theorem focusBounds_of_scattering {M C R : ℝ} {N : ℕ} {X k : ℂ}
    (hN : 2 ≤ N) (hX : ‖X‖ ≤ R)
    (hk : ‖k - focusLead M (fun j : Fin N => focusKernel j X)‖ ≤ C * focusRate N) :
    FocusBounds M (focusAngularConstant R) C (fun j : Fin N => focusKernel j X) k
      (besselV0 X) where
  angular_nonneg := focusAngularConstant_nonneg ((norm_nonneg X).trans hX)
  scattering := hk
  fastOne := focusFastOne_bound hN hX
  fastTwo := focusFastTwo_bound hN hX
  slow := focusSlow_bound (by omega) hX

/-- PI525 (11) for the unit incident plane wave at every point of the
observation ball, with the radial scattering remainder in (10) explicit. -/
theorem focusFree_pointwise {M C R : ℝ} {N : ℕ} {X k : ℂ}
    (hM : 0 < M) (hN : 2 ≤ N) (hX : ‖X‖ ≤ R)
    (hk : ‖k - focusLead M (fun j : Fin N => focusKernel j X)‖ ≤ C * focusRate N) :
    dist (focusFree M N (planeWave 1 1 X) k) (besselV0 X) ≤
      2 / √(2 / π) / M + focusTail M (focusAngularConstant R) C N := by
  have h := (focusBounds_of_scattering hN hX hk).free_dist_le hM (by omega) (planeWave 1 1 X)
  simpa only [focusIncidentConstant, norm_planeWave, mul_one] using h

section BallEstimates

open MeasureTheory
open scoped ENNReal

/-- The observation norm uses ordinary area measure on the open ball. -/
def focusBallMeasure (R : ℝ) : Measure ℂ :=
  volume.restrict (Metric.ball (0 : ℂ) R)

def focusL2Bound (R B : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal B * (volume (Metric.ball (0 : ℂ) R)) ^ (1 / 2 : ℝ)

theorem focusBall_eLpNorm {R B : ℝ} {f : ℂ → ℂ}
    (h : ∀ X : ℂ, ‖X‖ ≤ R → ‖f X‖ ≤ B) :
    eLpNorm f 2 (focusBallMeasure R) ≤ focusL2Bound R B := by
  have hae : ∀ᵐ X ∂focusBallMeasure R, ‖f X‖ ≤ B := by
    unfold focusBallMeasure
    filter_upwards [ae_restrict_mem measurableSet_ball] with X hX
    rw [Metric.mem_ball, dist_zero_right] at hX
    exact h X hX.le
  have hh := eLpNorm_le_of_ae_bound (p := 2) hae
  unfold focusBallMeasure at hh
  rw [Measure.restrict_apply_univ] at hh
  unfold focusL2Bound focusBallMeasure
  rw [mul_comm]
  simpa only [ENNReal.toReal_ofNat, one_div] using hh

theorem focusL2Bound_ne_top (R B : ℝ) : focusL2Bound R B ≠ ∞ := by
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
  exact (ENNReal.rpow_lt_top_of_nonneg (by norm_num) measure_ball_lt_top.ne).ne

/-- In the Hilbert space on the observation ball one gains exactly the
square root of its area in passing from a pointwise bound to the norm. -/
theorem focusBall_norm_toLp {R B : ℝ} {f : ℂ → ℂ} (hB : 0 ≤ B)
    (hf : MemLp f 2 (focusBallMeasure R))
    (h : ∀ X : ℂ, ‖X‖ ≤ R → ‖f X‖ ≤ B) :
    ‖hf.toLp f‖ ≤ B * √((volume (Metric.ball (0 : ℂ) R)).toReal) := by
  rw [Lp.norm_toLp]
  refine (ENNReal.toReal_mono (focusL2Bound_ne_top R B) (focusBall_eLpNorm h)).trans ?_
  rw [focusL2Bound, ENNReal.toReal_mul, ENNReal.toReal_ofReal hB, ← ENNReal.toReal_rpow,
    Real.sqrt_eq_rpow]

theorem focusAngular_L2 {N : ℕ} (hN : 2 ≤ N) (R : ℝ) :
    let B := focusL2Bound R (focusAngularConstant R * focusAngularRate N)
    eLpNorm (fun X : ℂ => focusFastOne (fun j : Fin N => focusKernel j X)) 2
      (focusBallMeasure R) ≤ B ∧
    eLpNorm (fun X : ℂ => focusSlow (fun j : Fin N => focusKernel j X) -
      (-Complex.I) • besselV0 X) 2 (focusBallMeasure R) ≤ B ∧
    eLpNorm (fun X : ℂ => focusFastTwo (fun j : Fin N => focusKernel j X)) 2
      (focusBallMeasure R) ≤ B := by
  exact ⟨focusBall_eLpNorm (fun _ hx => focusFastOne_bound hN hx),
    focusBall_eLpNorm (fun _ hx => focusSlow_bound (by omega) hx),
    focusBall_eLpNorm (fun _ hx => focusFastTwo_bound hN hx)⟩

theorem focusFree_L2 {M C R : ℝ} {N : ℕ} {k : ℂ → ℂ}
    (hM : 0 < M) (hN : 2 ≤ N)
    (hk : ∀ X : ℂ, ‖X‖ ≤ R →
      ‖k X - focusLead M (fun j : Fin N => focusKernel j X)‖ ≤ C * focusRate N) :
    eLpNorm (fun X : ℂ => focusFree M N (planeWave 1 1 X) (k X) - besselV0 X) 2
      (focusBallMeasure R) ≤
      focusL2Bound R (2 / √(2 / π) / M + focusTail M (focusAngularConstant R) C N) := by
  refine focusBall_eLpNorm ?_
  intro X hX
  rw [← dist_eq_norm]
  exact focusFree_pointwise hM hN hX (hk X hX)

/-- Choose the amplitude first. For every sufficiently large amplitude, the
number of disks can then be chosen finite. The bound on the scattering
error may depend on the amplitude, but is uniform over the observation ball. -/
theorem eventually_focusFree_L2_lt {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε)
    {C : ℕ → ℝ} {k : ℕ → ℕ → ℂ → ℂ}
    (hk : ∀ᶠ M : ℕ in Filter.atTop, ∀ᶠ N : ℕ in Filter.atTop, ∀ X : ℂ, ‖X‖ ≤ R →
      ‖k M N X - focusLead M (fun j : Fin N => focusKernel j X)‖ ≤ C M * focusRate N) :
    ∀ᶠ M : ℕ in Filter.atTop, ∀ᶠ N : ℕ in Filter.atTop,
      eLpNorm (fun X : ℂ => focusFree M N (planeWave 1 1 X) (k M N X) - besselV0 X) 2
        (focusBallMeasure R) < ENNReal.ofReal ε := by
  let A := √((volume (Metric.ball (0 : ℂ) R)).toReal)
  have hfirst : ∀ᶠ M : ℕ in Filter.atTop, 2 / √(2 / π) / M * A < ε / 2 :=
    ((tendsto_natCast_atTop_atTop.const_div_atTop (2 / √(2 / π))).mul_const A).eventually_lt_const (by simpa only [zero_mul] using half_pos hε)
  filter_upwards [Filter.eventually_gt_atTop 0, hk, hfirst] with M hM hkM hMsmall
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hsecond : ∀ᶠ N : ℕ in Filter.atTop,
      focusTail M (focusAngularConstant R) (C M) N * A < ε / 2 :=
    ((focusTail_tendsto_zero M (focusAngularConstant R) (C M)).mul_const A).eventually_lt_const (by simpa only [zero_mul] using half_pos hε)
  filter_upwards [Filter.eventually_ge_atTop 2, hkM, hsecond] with N hN hkN hNsmall
  refine lt_of_le_of_lt (focusFree_L2 hM' hN hkN) ?_
  have hz : ‖(0 : ℂ)‖ ≤ R := by rwa [norm_zero]
  have hB := dist_nonneg.trans (focusFree_pointwise hM' hN hz (hkN _ hz))
  rw [← ENNReal.toReal_lt_toReal (focusL2Bound_ne_top _ _) ENNReal.ofReal_ne_top,
    focusL2Bound, ENNReal.toReal_mul, ENNReal.toReal_ofReal hB, ENNReal.toReal_ofReal hε.le,
    ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow, add_mul]
  exact lt_of_lt_of_eq (add_lt_add hMsmall hNsmall) (by ring)

end BallEstimates

end FPW
