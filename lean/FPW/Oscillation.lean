import FPW.Prelude
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Cancellation on a half-open block of the microdisk ring

Angles are measured in radians. All sums are finite, and the last forward
difference used on `Ico m n` ends at `n`.
-/

namespace FPW
open Finset
open scoped Real

/-- The unit complex exponential of a real phase. -/
noncomputable def oscExp (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

@[simp] theorem norm_oscExp (x : ℝ) : ‖oscExp x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I x

theorem oscExp_add (x y : ℝ) : oscExp (x + y) = oscExp x * oscExp y := by
  simp only [oscExp, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem oscExp_add_period (x : ℝ) : oscExp (x + 2 * π) = oscExp x := by
  rw [oscExp_add]
  have h : oscExp (2 * π) = 1 := by
    simp only [oscExp, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I]
  rw [h, mul_one]

/-- Finite summation by parts with both boundary contributions displayed. -/
theorem osc_summation_by_parts (a z : ℕ → ℂ) {m n : ℕ} (hmn : m ≤ n) :
    ∑ i ∈ Ico m (n + 1), a i * (z (i + 1) - z i) =
      a n * z (n + 1) - a m * z m -
        ∑ i ∈ Ico m n, (a (i + 1) - a i) * z (i + 1) := by
  induction n, hmn using Nat.le_induction with
  | base => simp [mul_sub]
  | succ n hmn ih =>
    rw [sum_Ico_succ_top (Nat.le_succ_of_le hmn), ih, sum_Ico_succ_top hmn]
    ring

/-- Abel's estimate for a decreasing nonnegative real amplitude on one block.
Only partial sums starting at the left endpoint are required. -/
theorem osc_weighted_bound (a : ℕ → ℝ) (f : ℕ → ℂ) {m n : ℕ} {B : ℝ}
    (hmn : m ≤ n) (apos : ∀ i, m ≤ i → i < n → 0 ≤ a i)
    (adec : ∀ i, m ≤ i → i + 1 < n → a (i + 1) ≤ a i)
    (hB : 0 ≤ B) (ha : 0 ≤ a m)
    (h : ∀ k, m ≤ k → k ≤ n → ‖∑ i ∈ Ico m k, f i‖ ≤ B) :
    ‖∑ i ∈ Ico m n, (a i : ℂ) * f i‖ ≤ a m * B := by
  by_cases he : n = m
  · rw [he, Ico_self, sum_empty, norm_zero]
    exact mul_nonneg ha hB
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have hmr : m ≤ r := by omega
  let z (i : ℕ) := ∑ j ∈ Ico m i, f j
  have hz : z m = 0 := by simp [z]
  have hid : ∀ i ∈ Ico m (r + 1), f i = z (i + 1) - z i := by
    intro i hi
    simp only [z, sum_Ico_succ_top (mem_Ico.mp hi).1, add_sub_cancel_left]
  have hsum : ∑ i ∈ Ico m (r + 1), (a i : ℂ) * f i =
      ∑ i ∈ Ico m (r + 1), (a i : ℂ) * (z (i + 1) - z i) := by
    exact sum_congr rfl fun i hi => congrArg ((a i : ℂ) * ·) (hid i hi)
  rw [hsum, osc_summation_by_parts (fun i => (a i : ℂ)) z hmr, hz, mul_zero, sub_zero]
  refine (norm_sub_le _ _).trans ?_
  have hr : ‖(a r : ℂ) * z (r + 1)‖ ≤ a r * B := by
    have har := apos r hmr (Nat.lt_succ_self r)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg har]
    exact mul_le_mul_of_nonneg_left (h _ hmn le_rfl) har
  have hs : ‖∑ i ∈ Ico m r, ((a (i + 1) : ℂ) - a i) * z (i + 1)‖ ≤
      (a m - a r) * B := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ Ico m r, (a i - a (i + 1)) * B := by
        refine sum_le_sum fun i hi => ?_
        obtain ⟨hl, hu⟩ := mem_Ico.mp hi
        have hd := adec i hl (Nat.succ_lt_succ hu)
        rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonpos (sub_nonpos.mpr hd), neg_sub]
        exact mul_le_mul_of_nonneg_left (h _ (by omega) (by omega)) (sub_nonneg.mpr hd)
      _ = _ := by
        rw [← sum_mul]
        have htel := sum_Ico_sub (fun i => -a i) hmr
        simp only [neg_sub_neg] at htel
        rw [htel]
  exact (add_le_add hr hs).trans (le_of_eq (by ring))

/-- The real cotangent factor in the inverse forward difference. -/
noncomputable def oscCot (x : ℝ) : ℝ := Real.cos (x / 2) / Real.sin (x / 2)

/-- The inverse forward difference on the open arc between two resonances. -/
noncomputable def oscInv (x : ℝ) : ℂ := (-1 - (oscCot x : ℂ) * Complex.I) / 2

theorem oscInv_mul (x : ℝ) (hl : 0 < x) (hu : x < 2 * π) :
    oscInv x * (oscExp x - 1) = 1 := by
  have hs : (Real.sin (x / 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hcos : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    have ht := Real.cos_two_mul' (x / 2)
    rw [mul_div_cancel₀ x (by norm_num : (2 : ℝ) ≠ 0)] at ht
    linarith [Real.sin_sq_add_cos_sq (x / 2)]
  have hsin : Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
    simpa only [mul_div_cancel₀ x (by norm_num : (2 : ℝ) ≠ 0)] using Real.sin_two_mul (x / 2)
  have hid : (Real.sin (x / 2) : ℂ) ^ 2 + (Real.cos (x / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq (x / 2)
  unfold oscInv oscCot oscExp
  rw [Complex.exp_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos, hcos, hsin]
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ofNat,
    Complex.ofReal_div, Complex.ofReal_pow]
  calc
    _ = (Real.sin (x / 2) : ℂ) ^ 2 - (Real.cos (x / 2) : ℂ) ^ 2 * Complex.I ^ 2 := by
      field_simp
      ring
    _ = 1 := by rw [Complex.I_sq, mul_neg_one, sub_neg_eq_add, hid]

theorem oscCot_antitone {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y < 2 * π) :
    oscCot y ≤ oscCot x := by
  unfold oscCot
  apply (div_le_div_iff₀ (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))).mpr
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi
    (show 0 ≤ y / 2 - x / 2 by linarith) (by linarith)
  rw [Real.sin_sub] at hs
  linarith

theorem oscCot_bound {x η : ℝ} (hη : 0 < η) (hl : η ≤ x) (hu : x ≤ 2 * π - η) :
    |oscCot x| ≤ π / η := by
  have hs : η / π ≤ Real.sin (x / 2) := by
    rcases le_total x π with h | h
    · refine le_trans ?_ (Real.mul_le_sin (by linarith) (by linarith))
      field_simp
      linarith
    · rw [← Real.sin_pi_sub (x / 2)]
      refine le_trans ?_ (Real.mul_le_sin (by linarith) (by linarith))
      field_simp
      linarith
  have hpos := lt_of_lt_of_le (by positivity : 0 < η / π) hs
  rw [oscCot, abs_div, abs_of_pos hpos]
  calc
    _ ≤ 1 / Real.sin (x / 2) := div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hpos.le
    _ ≤ 1 / (η / π) := one_div_le_one_div_of_le (by positivity) hs
    _ = π / η := by field_simp

private theorem osc_norm_two : ‖(2 : ℂ)‖ = 2 := by
  rw [← Complex.ofReal_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]

theorem oscInv_bound {x η : ℝ} (hη : 0 < η) (hl : η ≤ x) (hu : x ≤ 2 * π - η) :
    ‖oscInv x‖ ≤ π / η := by
  have h1 : 1 ≤ π / η := (one_le_div hη).mpr (by linarith)
  rw [oscInv, norm_div, osc_norm_two]
  refine (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr ?_
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg, norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]
  linarith [oscCot_bound hη hl hu]

theorem oscInv_variation {x y : ℝ} (hy : 0 < y) (hyx : y ≤ x) (hx : x < 2 * π) :
    ‖oscInv y - oscInv x‖ = (oscCot y - oscCot x) / 2 := by
  have he : oscInv y - oscInv x = -(((oscCot y - oscCot x : ℝ) : ℂ) * Complex.I) / 2 := by
    rw [oscInv, oscInv, Complex.ofReal_sub]
    ring
  rw [he, norm_div, osc_norm_two, norm_neg, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (oscCot_antitone hy hyx hx))]

/-- A first-difference estimate on any one good arc. The real sequence `d`
may use any lifts of the angle differences with the indicated ratios. -/
theorem osc_first_difference_lift (φ d : ℕ → ℝ) {m n : ℕ} {η : ℝ}
    (hmn : m ≤ n) (hη : 0 < η)
    (hratio : ∀ i, m ≤ i → i < n →
      oscExp (φ (i + 1)) = oscExp (d i) * oscExp (φ i))
    (hgood : ∀ i, m ≤ i → i < n → η ≤ d i ∧ d i ≤ 2 * π - η)
    (hdec : ∀ i, m ≤ i → i + 1 < n → d (i + 1) ≤ d i) :
    ‖∑ i ∈ Ico m n, oscExp (φ i)‖ ≤ 3 * (π / η) := by
  by_cases he : n = m
  · rw [he, Ico_self, sum_empty, norm_zero]
    positivity
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have hmr : m ≤ r := by omega
  let z (i : ℕ) := oscExp (φ i)
  let a (i : ℕ) := oscInv (d i)
  have hz (i : ℕ) : ‖z i‖ = 1 := norm_oscExp _
  have hconv : ∑ i ∈ Ico m (r + 1), oscExp (φ i) =
      ∑ i ∈ Ico m (r + 1), a i * (z (i + 1) - z i) := by
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨hl, hu⟩ := mem_Ico.mp hi
    obtain ⟨hx, hy⟩ := hgood i hl hu
    change oscExp (φ i) = oscInv (d i) * (oscExp (φ (i + 1)) - oscExp (φ i))
    rw [hratio i hl hu, ← sub_one_mul, ← mul_assoc, oscInv_mul _ (by linarith)
      (by linarith), one_mul]
  rw [hconv, osc_summation_by_parts a z hmr]
  have hb (i : ℕ) (hl : m ≤ i) (hu : i ≤ r) : ‖a i‖ ≤ π / η := by
    obtain ⟨hx, hy⟩ := hgood i hl (Nat.lt_succ_of_le hu)
    exact oscInv_bound hη hx hy
  have hboundary : ‖a r * z (r + 1) - a m * z m‖ ≤ 2 * (π / η) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, hz, hz, mul_one, mul_one, two_mul]
    exact add_le_add (hb r hmr le_rfl) (hb m le_rfl hmr)
  have hv : ‖∑ i ∈ Ico m r, (a (i + 1) - a i) * z (i + 1)‖ ≤ π / η := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ = ∑ i ∈ Ico m r, (oscCot (d (i + 1)) - oscCot (d i)) / 2 := by
        refine sum_congr rfl fun i hi => ?_
        obtain ⟨hl, hu⟩ := mem_Ico.mp hi
        have hy := (hgood (i + 1) (by omega) (by omega)).1
        have hx := (hgood i hl (by omega)).2
        rw [norm_mul, hz, mul_one]
        exact oscInv_variation (by linarith) (hdec i hl (by omega)) (by linarith)
      _ = (oscCot (d r) - oscCot (d m)) / 2 := by
        simp only [div_eq_mul_inv, ← sum_mul, sum_Ico_sub (fun i => oscCot (d i)) hmr]
      _ ≤ _ := by
        obtain ⟨hx, hy⟩ := hgood r hmr (Nat.lt_succ_self _)
        obtain ⟨hx', hy'⟩ := hgood m le_rfl (by omega)
        linarith [(abs_le.mp (oscCot_bound hη hx hy)).2, (abs_le.mp (oscCot_bound hη hx' hy')).1]
  exact (norm_sub_le _ _).trans ((add_le_add hboundary hv).trans (le_of_eq (by ring)))

/-- First-difference bound for ordinary real phases with no change of lift. -/
theorem osc_first_difference (φ : ℕ → ℝ) {m n : ℕ} {η : ℝ}
    (hmn : m ≤ n) (hη : 0 < η)
    (hgood : ∀ i, m ≤ i → i < n →
      η ≤ φ (i + 1) - φ i ∧ φ (i + 1) - φ i ≤ 2 * π - η)
    (hdec : ∀ i, m ≤ i → i + 1 < n →
      φ (i + 2) - φ (i + 1) ≤ φ (i + 1) - φ i) :
    ‖∑ i ∈ Ico m n, oscExp (φ i)‖ ≤ 3 * (π / η) := by
  refine osc_first_difference_lift φ (fun i => φ (i + 1) - φ i) hmn hη ?_ hgood hdec
  intro i _ _
  rw [← oscExp_add, sub_add_cancel]

/-- A decreasing sequence crosses a threshold at most once on a finite block.
The cut may be either endpoint. -/
theorem osc_cut (d : ℕ → ℝ) (t : ℝ) {m n : ℕ} (hmn : m ≤ n)
    (hdec : ∀ i, m ≤ i → i + 1 < n → d (i + 1) ≤ d i) :
    ∃ c, m ≤ c ∧ c ≤ n ∧
      (∀ i, m ≤ i → i < c → t ≤ d i) ∧ (∀ i, c ≤ i → i < n → d i < t) := by
  induction n, hmn using Nat.le_induction with
  | base => exact ⟨m, le_rfl, le_rfl, by intros; omega, by intros; omega⟩
  | succ n hmn ih =>
    obtain ⟨c, hmc, hcn, hL, hR⟩ := ih (fun i hi hu => hdec i hi (by omega))
    by_cases ht : d n < t
    · refine ⟨c, hmc, by omega, hL, ?_⟩
      intro i hi hu
      by_cases he : i = n
      · exact he.symm ▸ ht
      · exact hR i hi (by omega)
    · have hc : c = n := by
        by_contra hne
        have h₁ := hR (n - 1) (by omega) (by omega)
        have h₂ := hdec (n - 1) (by omega) (by omega)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h₂
        exact ht (h₂.trans_lt h₁)
      refine ⟨n + 1, by omega, le_rfl, ?_, by intros; omega⟩
      intro i hi hu
      by_cases he : i = n
      · rw [he]
        exact le_of_not_gt ht
      · exact hL i hi (by omega)

/-- Counting the resonant block from a uniform second-difference gap. -/
theorem osc_bad_count (d : ℕ → ℝ) {m n : ℕ} {η δ : ℝ} (hmn : m ≤ n)
    (hη : 0 < η) (hδ : 0 < δ)
    (hband : ∀ i, m ≤ i → i < n → -η ≤ d i ∧ d i ≤ η)
    (hgap : ∀ i, m ≤ i → i + 1 < n → δ ≤ d i - d (i + 1)) :
    ((n - m : ℕ) : ℝ) ≤ 1 + 2 * η / δ := by
  by_cases he : n = m
  · rw [he, Nat.sub_self, Nat.cast_zero]
    positivity
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have hmr : m ≤ r := by omega
  have ht : ((r - m : ℕ) : ℝ) * δ ≤ d m - d r := by
    calc
      _ = ∑ _i ∈ Ico m r, δ := by rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Ico m r, (d i - d (i + 1)) := by
        refine sum_le_sum fun i hi => ?_
        obtain ⟨hl, hu⟩ := mem_Ico.mp hi
        exact hgap i hl (Nat.succ_lt_succ hu)
      _ = d m - d r := by
        have htel := sum_Ico_sub (fun i => -d i) hmr
        simpa only [neg_sub_neg] using htel
  have he' : r.succ - m = r - m + 1 := by omega
  rw [he', Nat.cast_add, Nat.cast_one, add_comm]
  refine add_le_add le_rfl ((le_div_iff₀ hδ).mpr ?_)
  linarith [(hband m le_rfl (by omega)).2, (hband r hmr (by omega)).1]

/-- Trivial bound, used only for the short resonant interval. -/
theorem osc_length_bound (φ : ℕ → ℝ) (m n : ℕ) :
    ‖∑ i ∈ Ico m n, oscExp (φ i)‖ ≤ ((n - m : ℕ) : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  simp [Nat.card_Ico]

/-- A discrete second-difference test. A lift may cross zero, so the proof
splits it into two good arcs and one resonant interval. -/
theorem osc_second_difference_lift (φ d : ℕ → ℝ) {m n : ℕ} {η δ : ℝ}
    (hmn : m ≤ n) (hη : 0 < η) (hδ : 0 < δ)
    (hratio : ∀ i, m ≤ i → i < n →
      oscExp (φ (i + 1)) = oscExp (d i) * oscExp (φ i))
    (hband : ∀ i, m ≤ i → i < n → -(2 * π) + η ≤ d i ∧ d i ≤ 2 * π - η)
    (hgap : ∀ i, m ≤ i → i + 1 < n → δ ≤ d i - d (i + 1)) :
    ‖∑ i ∈ Ico m n, oscExp (φ i)‖ ≤ 6 * (π / η) + 1 + 2 * η / δ := by
  have hdec (i : ℕ) (hl : m ≤ i) (hu : i + 1 < n) : d (i + 1) ≤ d i := by
    linarith [hgap i hl hu]
  obtain ⟨a, hma, han, hL, hR⟩ := osc_cut d η hmn hdec
  obtain ⟨b, hab, hbn, hM, hS⟩ := osc_cut d (-η) han
    (fun i hi hu => hdec i (by omega) hu)
  have h₁ : ‖∑ i ∈ Ico m a, oscExp (φ i)‖ ≤ 3 * (π / η) := by
    refine osc_first_difference_lift φ d hma hη (fun i hl hu =>
      hratio i hl (by omega)) ?_ (fun i hl hu => hdec i hl (by omega))
    exact fun i hl hu => ⟨hL i hl hu, (hband i hl (by omega)).2⟩
  have h₂ : ‖∑ i ∈ Ico a b, oscExp (φ i)‖ ≤ 1 + 2 * η / δ := by
    refine (osc_length_bound φ a b).trans (osc_bad_count d hab hη hδ ?_
      (fun i hl hu => hgap i (by omega) (by omega)))
    exact fun i hl hu => ⟨hM i hl hu, (hR i hl (by omega)).le⟩
  have h₃ : ‖∑ i ∈ Ico b n, oscExp (φ i)‖ ≤ 3 * (π / η) := by
    refine osc_first_difference_lift φ (fun i => d i + 2 * π) hbn hη ?_ ?_ ?_
    · intro i hl hu
      rw [oscExp_add_period]
      exact hratio i (by omega) hu
    · intro i hl hu
      constructor <;> linarith [(hband i (by omega) hu).1, hS i hl hu]
    · exact fun i hl hu => add_le_add_left (hdec i (by omega) hu) _
  rw [← sum_Ico_consecutive (fun i => oscExp (φ i)) (hma.trans hab) hbn,
    ← sum_Ico_consecutive (fun i => oscExp (φ i)) hma hab]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃).trans ?_
  exact le_of_eq (by ring)

/-- Second-difference estimate with the ordinary lift. -/
theorem osc_second_difference (φ : ℕ → ℝ) {m n : ℕ} {η δ : ℝ}
    (hmn : m ≤ n) (hη : 0 < η) (hδ : 0 < δ)
    (hband : ∀ i, m ≤ i → i < n →
      -(2 * π) + η ≤ φ (i + 1) - φ i ∧ φ (i + 1) - φ i ≤ 2 * π - η)
    (hgap : ∀ i, m ≤ i → i + 1 < n →
      δ ≤ (φ (i + 1) - φ i) - (φ (i + 2) - φ (i + 1))) :
    ‖∑ i ∈ Ico m n, oscExp (φ i)‖ ≤ 6 * (π / η) + 1 + 2 * η / δ := by
  refine osc_second_difference_lift φ (fun i => φ (i + 1) - φ i)
    hmn hη hδ ?_ hband hgap
  intro i _ _
  rw [← oscExp_add, sub_add_cancel]

/-- Chord lengths for the ring of radius `N / 5`. -/
noncomputable def oscChord (N : ℝ) (i : ℕ) : ℝ :=
  2 * (N / 5) * Real.sin ((i : ℝ) * (π / N))

private theorem osc_angle_le {N : ℝ} {i : ℕ} (hN : 0 < N) (hi : (i : ℝ) ≤ N / 2) :
    (i : ℝ) * (π / N) ≤ π / 2 := by
  calc
    _ ≤ N / 2 * (π / N) := mul_le_mul_of_nonneg_right hi (by positivity)
    _ = _ := by field_simp

theorem oscChord_lower {N : ℝ} {i : ℕ} (hN : 0 < N) (hi : (i : ℝ) ≤ N / 2) :
    4 * (i : ℝ) / 5 ≤ oscChord N i := by
  have hs := Real.mul_le_sin (by positivity) (osc_angle_le hN hi)
  calc
    _ = 2 * (N / 5) * (2 / π * ((i : ℝ) * (π / N))) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)

theorem oscChord_mono {N : ℝ} {i j : ℕ} (hN : 0 < N)
    (hij : i ≤ j) (hj : (j : ℝ) ≤ N / 2) : oscChord N i ≤ oscChord N j := by
  unfold oscChord
  refine mul_le_mul_of_nonneg_left (Real.sin_le_sin_of_le_of_le_pi_div_two
    ?_ (osc_angle_le hN hj) ?_) (by positivity)
  · exact le_trans (neg_nonpos.mpr (by positivity)) (by positivity)
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (by positivity)

theorem oscChord_step {N : ℝ} (hN : 0 < N) (i : ℕ) :
    |oscChord N (i + 1) - oscChord N i| ≤ 2 * π / 5 := by
  unfold oscChord
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 * (N / 5))]
  refine le_trans (mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le _ _)
    (by positivity)) ?_
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_sub_cancel_left,
    abs_of_pos (by positivity : 0 < π / N)]
  exact le_of_eq (by field_simp)

private theorem osc_sin_gap (x h : ℝ) :
    (Real.sin x - Real.sin (x - h)) - (Real.sin (x + h) - Real.sin x) =
      4 * Real.sin x * Real.sin (h / 2) ^ 2 := by
  have hcos : Real.cos h = 1 - 2 * Real.sin (h / 2) ^ 2 := by
    have ht := Real.cos_two_mul' (h / 2)
    rw [mul_div_cancel₀ h (by norm_num : (2 : ℝ) ≠ 0)] at ht
    linarith [Real.sin_sq_add_cos_sq (h / 2)]
  rw [Real.sin_add, Real.sin_sub, hcos]
  ring

/-- Exact second difference, before taking any estimates. -/
theorem oscChord_gap (N : ℝ) (i : ℕ) :
    (oscChord N (i + 1) - oscChord N i) -
      (oscChord N (i + 2) - oscChord N (i + 1)) =
      4 * oscChord N (i + 1) * Real.sin (π / N / 2) ^ 2 := by
  have h := osc_sin_gap (((i : ℝ) + 1) * (π / N)) (π / N)
  rw [show ((i : ℝ) + 1) * (π / N) - π / N = (i : ℝ) * (π / N) by ring,
    show ((i : ℝ) + 1) * (π / N) + π / N = ((i : ℝ) + 2) * (π / N) by ring] at h
  simp only [oscChord, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  rw [← mul_sub, ← mul_sub, ← mul_sub, h]
  ring

theorem oscChord_gap_lower {N P : ℝ} {i : ℕ} (hN : 1 ≤ N) (hP : 0 < P)
    (hl : P ≤ (i : ℝ)) (hu : ((i + 1 : ℕ) : ℝ) ≤ N / 2) :
    P / N ^ 2 ≤ (oscChord N (i + 1) - oscChord N i) -
      (oscChord N (i + 2) - oscChord N (i + 1)) := by
  have hN' : 0 < N := by linarith
  have hch : P ≤ 4 * oscChord N (i + 1) := by
    have ht := oscChord_lower hN' hu
    rw [Nat.cast_add, Nat.cast_one] at ht
    linarith
  have hsin : 1 / N ≤ Real.sin (π / N / 2) := by
    have hpi : π / N ≤ π := div_le_self Real.pi_pos.le hN
    refine le_trans ?_ (Real.mul_le_sin (by positivity) (by linarith))
    exact le_of_eq (by field_simp)
  rw [oscChord_gap]
  calc
    _ = P * (1 / N) ^ 2 := by ring
    _ ≤ P * Real.sin (π / N / 2) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsin _) hP.le
    _ ≤ _ := mul_le_mul_of_nonneg_right hch (sq_nonneg _)

/-- Reducing a Fourier tilt to the central period is valid even at either endpoint. -/
theorem osc_reduce_tilt {β : ℝ} (hβ : |β| ≤ 2 * π) :
    ∃ b, |b| ≤ π ∧ oscExp b = oscExp β := by
  obtain ⟨hl, hu⟩ := abs_le.mp hβ
  by_cases hp : π < β
  · refine ⟨β - 2 * π, abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
    have h := oscExp_add_period (β - 2 * π)
    rw [sub_add_cancel] at h
    exact h.symm
  by_cases hm : β < -π
  · exact ⟨β + 2 * π, abs_le.mpr ⟨by linarith, by linarith⟩, oscExp_add_period _⟩
  exact ⟨β, abs_le.mpr ⟨by linarith, by linarith⟩, rfl⟩

/-- Uniform partial sum bound for any subinterval above `P` in the first
half-ring, with either sign of a Fourier frequency. -/
theorem osc_ring_unweighted {N P β : ℝ} {m n : ℕ}
    (hN : 1 ≤ N) (hP : 0 < P) (hPN : P ≤ N)
    (hβ : |β| ≤ 2 * π) (hmn : m ≤ n) (hm : P ≤ (m : ℝ))
    (hn : ∀ i : ℕ, i < n → (i : ℝ) ≤ N / 2) :
    ‖∑ i ∈ Ico m n, oscExp (oscChord N i + β * i)‖ ≤
      (6 * π + 3) * (N / √P) := by
  have hN' : 0 < N := by linarith
  have hs : 0 < √P := Real.sqrt_pos.mpr hP
  have hsN : √P ≤ N := (Real.sqrt_le_left hN'.le).mpr (by nlinarith)
  have hη : 0 < √P / N := by positivity
  have hη' : √P / N ≤ 1 := (div_le_one hN').mpr hsN
  have hδ : 0 < P / N ^ 2 := by positivity
  obtain ⟨b, hb, he⟩ := osc_reduce_tilt hβ
  let d (i : ℕ) := oscChord N (i + 1) - oscChord N i + b
  have hratio (i : ℕ) (_hl : m ≤ i) (_hu : i < n) :
      oscExp (oscChord N (i + 1) + β * ((i + 1 : ℕ) : ℝ)) =
        oscExp (d i) * oscExp (oscChord N i + β * i) := by
    unfold d
    rw [oscExp_add (oscChord N (i + 1) - oscChord N i), he,
      ← oscExp_add, ← oscExp_add]
    congr 1
    rw [Nat.cast_add, Nat.cast_one]
    ring
  have hband (i : ℕ) (_hl : m ≤ i) (_hu : i < n) :
      -(2 * π) + √P / N ≤ d i ∧ d i ≤ 2 * π - √P / N := by
    obtain ⟨hl, hu⟩ := abs_le.mp (oscChord_step hN' i)
    obtain ⟨hl', hu'⟩ := abs_le.mp hb
    unfold d
    constructor <;> linarith [Real.two_le_pi]
  have hgap (i : ℕ) (hl : m ≤ i) (hu : i + 1 < n) :
      P / N ^ 2 ≤ d i - d (i + 1) := by
    unfold d
    rw [add_sub_add_right_eq_sub]
    exact oscChord_gap_lower hN hP (hm.trans (Nat.cast_le.mpr hl)) (hn _ hu)
  refine (osc_second_difference_lift (fun i => oscChord N i + β * i) d
    hmn hη hδ hratio hband hgap).trans ?_
  have hc : 2 * (√P / N) / (P / N ^ 2) = 2 * (N / √P) := by
    field_simp
    nlinarith [Real.sq_sqrt hP.le]
  have hc' : π / (√P / N) = π * (N / √P) := by field_simp
  rw [hc, hc']
  linarith [(one_le_div hs).mpr hsN]

/-- The leading oscillatory term of the Hankel expansion on an arbitrary
first-half block is bounded by `(12π + 6) N / P`. -/
theorem osc_ring_weighted {N P β : ℝ} {m n : ℕ}
    (hN : 1 ≤ N) (hP : 0 < P) (hPN : P ≤ N)
    (hβ : |β| ≤ 2 * π) (hmn : m ≤ n) (hm : P ≤ (m : ℝ))
    (hmc : (m : ℝ) ≤ N / 2) (hn : ∀ i : ℕ, i < n → (i : ℝ) ≤ N / 2) :
    ‖∑ i ∈ Ico m n, ((1 / √(oscChord N i) : ℝ) : ℂ) *
      oscExp (oscChord N i + β * i)‖ ≤ (12 * π + 6) * (N / P) := by
  have hN' : 0 < N := by linarith
  have hs : 0 < √P := Real.sqrt_pos.mpr hP
  let a (i : ℕ) := 1 / √(oscChord N i)
  have ha (i : ℕ) : 0 ≤ a i := by unfold a; positivity
  have hd (i : ℕ) (hl : m ≤ i) (hu : i + 1 < n) : a (i + 1) ≤ a i := by
    have ht := oscChord_lower hN' (hn i (by omega))
    have him : P ≤ (i : ℝ) := hm.trans (Nat.cast_le.mpr hl)
    refine one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith)) ?_
    exact Real.sqrt_le_sqrt (oscChord_mono hN' (Nat.le_succ i) (hn _ hu))
  have hb : a m ≤ 2 / √P := by
    have ht := oscChord_lower hN' hmc
    have haux : √P / 2 ≤ √(oscChord N m) := by
      refine (Real.le_sqrt (by positivity) (by linarith)).mpr ?_
      rw [div_pow, Real.sq_sqrt hP.le]
      linarith
    calc
      _ ≤ 1 / (√P / 2) := one_div_le_one_div_of_le (by positivity) haux
      _ = _ := by field_simp
  refine (osc_weighted_bound a (fun i => oscExp (oscChord N i + β * i))
    (B := (6 * π + 3) * (N / √P)) hmn (fun i _ _ => ha i) hd
    (by positivity) (ha m) ?_).trans ?_
  · intro k hmk hkn
    exact osc_ring_unweighted hN hP hPN hβ hmk hm
      (fun i hi => hn i (lt_of_lt_of_le hi hkn))
  · refine (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤
      (6 * π + 3) * (N / √P))).trans ?_
    refine le_of_eq ?_
    field_simp
    nlinarith [Real.sq_sqrt hP.le, congrArg (fun t => (12 * π + 6) * t) (Real.sq_sqrt hP.le)]

private theorem osc_amplitude_step {N : ℝ} {i : ℕ} (hN : 0 < N) (hl : 1 ≤ i)
    (hu : (i : ℝ) ≤ N / 2) :
    1 / √(oscChord N i) ≤ 6 * (√((i + 1 : ℕ) : ℝ) - √(i : ℝ)) := by
  have hi : (1 : ℝ) ≤ i := by exact_mod_cast hl
  have hi' : 0 < (i : ℝ) := by linarith
  have hs : 0 < √(i : ℝ) := Real.sqrt_pos.mpr hi'
  have hsi := Real.sq_sqrt hi'.le
  have hsi' := Real.sq_sqrt (show 0 ≤ (i : ℝ) + 1 by positivity)
  have ht := oscChord_lower hN hu
  have haux : √(i : ℝ) / 2 ≤ √(oscChord N i) := by
    refine (Real.le_sqrt (by positivity) (by linarith)).mpr ?_
    rw [div_pow, hsi]
    linarith
  have hs2 : √((i : ℝ) + 1) ≤ 2 * √(i : ℝ) := by
    refine (Real.sqrt_le_left (by positivity)).mpr ?_
    rw [mul_pow, hsi]
    linarith
  have hd : 0 ≤ √((i : ℝ) + 1) - √(i : ℝ) := sub_nonneg.mpr
    (Real.sqrt_le_sqrt (by linarith))
  rw [Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ 1 / (√(i : ℝ) / 2) := one_div_le_one_div_of_le (by positivity) haux
    _ ≤ _ := by
      refine (div_le_iff₀ (by positivity)).mpr ?_
      nlinarith [mul_le_mul_of_nonneg_left hs2 hd]

/-- Absolute-value estimate for the low-index part of the half-ring. -/
theorem osc_ring_near {N : ℝ} {n : ℕ} (β : ℝ) (hN : 0 < N) (h1 : 1 ≤ n)
    (hn : ∀ i : ℕ, i < n → (i : ℝ) ≤ N / 2) :
    ‖∑ i ∈ Ico 1 n, ((1 / √(oscChord N i) : ℝ) : ℂ) *
      oscExp (oscChord N i + β * i)‖ ≤ 6 * √(n : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ Ico 1 n, 6 * (√((i + 1 : ℕ) : ℝ) - √(i : ℝ)) := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨hl, hu⟩ := mem_Ico.mp hi
      rw [norm_mul, norm_oscExp, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      exact osc_amplitude_step hN hl (hn _ hu)
    _ ≤ _ := by
      rw [← mul_sum, sum_Ico_sub (fun i => √(i : ℝ)) h1, Nat.cast_one, Real.sqrt_one]
      linarith

/-- Cancellation of the leading Hankel term over an entire half-ring.
With cutoff `ceil (N^(2/3))`, a single application of the second-difference
bound on the tail suffices. The `N^(1/3)` factor is uniform in the tilt. -/
theorem osc_ring_half {N β : ℝ} {n : ℕ}
    (hN : 1 ≤ N) (hβ : |β| ≤ 2 * π)
    (hn : ∀ i : ℕ, i < n → (i : ℝ) ≤ N / 2) :
    ‖∑ i ∈ Ico 1 n, ((1 / √(oscChord N i) : ℝ) : ℂ) *
      oscExp (oscChord N i + β * i)‖ ≤
      (12 * π + 18) * N ^ ((1 : ℝ) / 3) := by
  have hN' : 0 < N := by linarith
  let q := N ^ ((1 : ℝ) / 3)
  have hq : 1 ≤ q := Real.one_le_rpow hN (by norm_num)
  have hq' : 0 < q := by linarith
  have hq3 : q ^ 3 = N := by
    unfold q
    rw [← Real.rpow_mul_natCast hN'.le]
    norm_num
  let P := q ^ 2
  have hp : 0 < P := by unfold P; positivity
  have hPN : P ≤ N := by
    calc
      _ = 1 * q ^ 2 := (one_mul _).symm
      _ ≤ q * q ^ 2 := mul_le_mul_of_nonneg_right hq hp.le
      _ = N := by rw [← pow_succ', hq3]
  have hfrac : N / P = q := (div_eq_iff hp.ne').mpr (by unfold P; rw [← pow_succ', hq3])
  let m := ⌈P⌉₊
  have hm : P ≤ (m : ℝ) := Nat.le_ceil P
  have hm1 : 1 ≤ m := Nat.ceil_pos.mpr hp
  have hm2 : (m : ℝ) < P + 1 := Nat.ceil_lt_add_one hp.le
  let f (i : ℕ) := ((1 / √(oscChord N i) : ℝ) : ℂ) * oscExp (oscChord N i + β * i)
  change ‖∑ i ∈ Ico 1 n, f i‖ ≤ (12 * π + 18) * q
  have hnear (k : ℕ) (hk : k ≤ m) (hk' : k ≤ n) :
      ‖∑ i ∈ Ico 1 k, f i‖ ≤ 12 * q := by
    by_cases h1 : 1 ≤ k
    · refine (osc_ring_near β hN' h1 (fun i hi => hn i (lt_of_lt_of_le hi hk'))).trans ?_
      have hroot : √(k : ℝ) ≤ 2 * q := by
        refine (Real.sqrt_le_left (by positivity)).mpr ?_
        have hkm : (k : ℝ) ≤ m := Nat.cast_le.mpr hk
        unfold P at hm2
        nlinarith
      linarith
    · rw [Ico_eq_empty_of_le (by omega : k ≤ 1), sum_empty, norm_zero]
      positivity
  rcases lt_or_ge m n with hmn | hnm
  · have hfar : ‖∑ i ∈ Ico m n, f i‖ ≤ (12 * π + 6) * q := by
      have h := osc_ring_weighted hN hp hPN hβ hmn.le hm (hn m hmn) hn
      rw [hfrac] at h
      exact h
    rw [← sum_Ico_consecutive f hm1 hmn.le]
    refine (norm_add_le _ _).trans ((add_le_add (hnear m le_rfl hmn.le) hfar).trans ?_)
    exact le_of_eq (by ring)
  · refine (hnear n hnm le_rfl).trans ?_
    nlinarith [mul_pos Real.pi_pos hq']

/-- Realization of either Fourier tilt of an `N`-point ring. -/
theorem osc_ring_mode {N k n : ℕ} (hN : 0 < N) (hk : k < N)
    (hn : ∀ i : ℕ, i < n → 2 * i ≤ N) (ε : ℝ) (hε : |ε| ≤ 1) :
    ‖∑ i ∈ Ico 1 n, ((1 / √(oscChord N i) : ℝ) : ℂ) *
      oscExp (oscChord N i + (ε * (2 * π * k / N)) * i)‖ ≤
      (12 * π + 18) * (N : ℝ) ^ ((1 : ℝ) / 3) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hk' : (k : ℝ) < N := by exact_mod_cast hk
  have hz : |ε * (2 * π * k / N)| ≤ 2 * π := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * π * k / N)]
    refine (mul_le_mul_of_nonneg_right hε (by positivity)).trans ?_
    rw [one_mul, div_le_iff₀ hN']
    exact mul_le_mul_of_nonneg_left hk'.le (by positivity)
  refine osc_ring_half (by exact_mod_cast hN) hz ?_
  intro i hi
  have hx : 2 * (i : ℝ) ≤ N := by exact_mod_cast hn i hi
  linarith

end FPW
