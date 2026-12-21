import FPW.Radiation

/-!
# C¹ flux cutoffs

The transition is the cubic 3t² − 2t³ on t in [0,1]. Expressing it by
two squared positive parts handles both joins with a single derivative
formula. The scale invariant bound applies at every cutoff index.
-/

noncomputable section
namespace FPW.Flow
open Filter Set
open scoped Topology

private def posSq (x : ℝ) : ℝ := max 0 x * x

private theorem posSq_hasDerivAt (x : ℝ) : HasDerivAt posSq (2 * max 0 x) x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [max_eq_left hx.le, mul_zero]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hx] with y hy
    rw [posSq, max_eq_left (le_of_lt hy), zero_mul]
  · subst x
    rw [hasDerivAt_iff_tendsto_slope, max_self, mul_zero]
    have hc : Continuous (fun y : ℝ => max 0 y) := continuous_const.max continuous_id
    have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    rw [max_self] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hne : y ≠ 0 := hy
    rw [slope_def_field, posSq, posSq, mul_zero, sub_zero, sub_zero, mul_div_cancel_right₀ _ hne]
  · rw [max_eq_right hx.le, two_mul]
    have h : HasDerivAt (fun y : ℝ => y * y) (x + x) x := by
      simpa [Pi.mul_def] using (hasDerivAt_id' x).mul (hasDerivAt_id' x)
    apply h.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [posSq, max_eq_right (le_of_lt hy)]

/-- Cutoff equal to zero below one and one above two. -/
def chi (s : ℝ) : ℝ :=
  posSq (s - 1) * (3 - 2 * (s - 1)) + posSq (s - 2) * (3 + 2 * (s - 2))

def chiD (s : ℝ) : ℝ := 6 * max 0 (s - 1) * max 0 (2 - s)

theorem chi_zero {s : ℝ} (h : s ≤ 1) : chi s = 0 := by
  simp [chi, posSq, max_eq_left (sub_nonpos.mpr h),
    max_eq_left (show s - 2 ≤ 0 by linarith)]

theorem chi_one {s : ℝ} (h : 2 ≤ s) : chi s = 1 := by
  simp only [chi, posSq, max_eq_right (sub_nonneg.mpr h),
    max_eq_right (show 0 ≤ s - 1 by linarith)]
  ring

theorem chi_cubic {s : ℝ} (h₁ : 1 ≤ s) (h₂ : s ≤ 2) :
    chi s = 3 * (s - 1) ^ 2 - 2 * (s - 1) ^ 3 := by
  simp only [chi, posSq, max_eq_right (sub_nonneg.mpr h₁), max_eq_left (sub_nonpos.mpr h₂)]
  ring

theorem chiD_zero_left {s : ℝ} (h : s ≤ 1) : chiD s = 0 := by
  simp [chiD, max_eq_left (sub_nonpos.mpr h)]

theorem chiD_zero_right {s : ℝ} (h : 2 ≤ s) : chiD s = 0 := by
  simp [chiD, max_eq_left (sub_nonpos.mpr h)]

theorem chi_hasDerivAt (s : ℝ) : HasDerivAt chi (chiD s) s := by
  have h₁ := (hasDerivAt_id' s).sub_const 1
  have h₂ := (hasDerivAt_id' s).sub_const 2
  have h := ((posSq_hasDerivAt (s - 1)).comp s h₁).mul ((h₁.const_mul 2).const_sub 3)
  have g := ((posSq_hasDerivAt (s - 2)).comp s h₂).mul ((h₂.const_mul 2).const_add 3)
  convert! h.add g using 1
  dsimp only [Function.comp_apply, posSq]
  rcases le_or_gt s 1 with h₀ | h₀
  · rw [chiD_zero_left h₀, max_eq_left (sub_nonpos.mpr h₀),
      max_eq_left (show s - 2 ≤ 0 by linarith)]
    ring
  rcases le_or_gt 2 s with h₃ | h₃
  · rw [chiD_zero_right h₃, max_eq_right (sub_nonneg.mpr h₀.le),
      max_eq_right (sub_nonneg.mpr h₃)]
    ring
  rw [chiD, max_eq_right (sub_nonneg.mpr h₀.le), max_eq_left (sub_nonpos.mpr h₃.le),
    max_eq_right (sub_nonneg.mpr h₃.le)]
  ring

theorem chi_deriv (s : ℝ) : deriv chi s = chiD s := (chi_hasDerivAt s).deriv

theorem chiD_continuous : Continuous chiD := by unfold chiD; fun_prop

theorem chi_C1 : ContDiff ℝ 1 chi := by
  apply contDiff_one_iff_deriv.mpr
  exact ⟨fun s => (chi_hasDerivAt s).differentiableAt, by
    rw [show deriv chi = chiD from funext chi_deriv]
    exact chiD_continuous⟩

theorem chi_continuous : Continuous chi := chi_C1.continuous

theorem chi_pos {s : ℝ} (h₁ : 1 < s) (h₂ : s < 2) : 0 < chi s := by
  rw [chi_cubic h₁.le h₂.le]
  have ht : 0 < s - 1 := by linarith
  have hu : 0 < 3 - 2 * (s - 1) := by linarith
  rw [show 3 * (s - 1) ^ 2 - 2 * (s - 1) ^ 3 = (s - 1) ^ 2 * (3 - 2 * (s - 1)) by ring]
  positivity

theorem chi_lt_one {s : ℝ} (h₁ : 1 < s) (h₂ : s < 2) : chi s < 1 := by
  rw [chi_cubic h₁.le h₂.le, ← sub_pos]
  have ht : 0 < 2 - s := by linarith
  have hu : 0 < 1 + 2 * (s - 1) := by linarith
  rw [show 1 - (3 * (s - 1) ^ 2 - 2 * (s - 1) ^ 3) = (2 - s) ^ 2 * (1 + 2 * (s - 1)) by ring]
  positivity

theorem chi_nonneg (s : ℝ) : 0 ≤ chi s := by
  rcases le_or_gt s 1 with h | h
  · rw [chi_zero h]
  rcases le_or_gt 2 s with h' | h'
  · rw [chi_one h']; exact zero_le_one
  exact (chi_pos h h').le

theorem chi_le_one (s : ℝ) : chi s ≤ 1 := by
  rcases le_or_gt s 1 with h | h
  · rw [chi_zero h]; exact zero_le_one
  rcases le_or_gt 2 s with h' | h'
  · rw [chi_one h']
  exact (chi_lt_one h h').le

theorem chiD_nonneg (s : ℝ) : 0 ≤ chiD s := by
  unfold chiD
  exact mul_nonneg (mul_nonneg (by norm_num) (le_max_left _ _)) (le_max_left _ _)

theorem chiD_pos {s : ℝ} (h₁ : 1 < s) (h₂ : s < 2) : 0 < chiD s := by
  unfold chiD
  exact mul_pos (mul_pos (by norm_num) (lt_max_of_lt_right (sub_pos.mpr h₁)))
    (lt_max_of_lt_right (sub_pos.mpr h₂))

theorem chiD_le (s : ℝ) : chiD s ≤ 3 / 2 := by
  rcases le_or_gt s 1 with h | h
  · rw [chiD_zero_left h]; norm_num
  rcases le_or_gt 2 s with h' | h'
  · rw [chiD_zero_right h']; norm_num
  rw [chiD, max_eq_right (sub_nonneg.mpr h.le), max_eq_right (sub_nonneg.mpr h'.le)]
  nlinarith only [sq_nonneg (2*s - 3)]

theorem chiD_bound (s : ℝ) : s * chiD s ≤ 4 := by
  rcases le_or_gt 2 s with h | h
  · rw [chiD_zero_right h, mul_zero]; norm_num
  exact (mul_le_mul_of_nonneg_right h.le (chiD_nonneg s)).trans
    (by linarith only [chiD_le s])

/-! ## Scaled cutoff on a shrinking collar -/

def cut (n : ℕ) (s : ℝ) : ℝ := chi (((n : ℝ) + 1) * s)
def cutD (n : ℕ) (s : ℝ) : ℝ := chiD (((n : ℝ) + 1) * s) * ((n : ℝ) + 1)

theorem cut_hasDerivAt (n : ℕ) (s : ℝ) : HasDerivAt (cut n) (cutD n s) s := by
  have h : HasDerivAt (fun x : ℝ => ((n : ℝ) + 1) * x) ((n : ℝ) + 1) s := by
    simpa only [mul_one] using (hasDerivAt_id' s).const_mul ((n : ℝ) + 1)
  exact (chi_hasDerivAt _).comp s h

theorem cut_deriv (n : ℕ) (s : ℝ) : deriv (cut n) s = cutD n s := (cut_hasDerivAt n s).deriv

theorem cut_C1 (n : ℕ) : ContDiff ℝ 1 (cut n) :=
  chi_C1.comp (f := fun x : ℝ => ((n : ℝ) + 1) * x) (by fun_prop)

theorem cut_continuous (n : ℕ) : Continuous (cut n) := (cut_C1 n).continuous

theorem cutD_continuous (n : ℕ) : Continuous (cutD n) :=
  (chiD_continuous.comp (show Continuous (fun x : ℝ => ((n : ℝ) + 1) * x) by fun_prop)).mul
    continuous_const

theorem cut_zero (n : ℕ) {s : ℝ} (h : s ≤ 1 / ((n : ℝ) + 1)) : cut n s = 0 :=
  chi_zero ((le_div_iff₀' (by positivity)).mp h)

theorem cut_one (n : ℕ) {s : ℝ} (h : 2 / ((n : ℝ) + 1) ≤ s) : cut n s = 1 :=
  chi_one ((div_le_iff₀' (by positivity)).mp h)

theorem cutD_zero_left (n : ℕ) {s : ℝ} (h : s ≤ 1 / ((n : ℝ) + 1)) : cutD n s = 0 := by
  rw [cutD, chiD_zero_left ((le_div_iff₀' (by positivity)).mp h), zero_mul]

theorem cutD_zero_right (n : ℕ) {s : ℝ} (h : 2 / ((n : ℝ) + 1) ≤ s) : cutD n s = 0 := by
  rw [cutD, chiD_zero_right ((div_le_iff₀' (by positivity)).mp h), zero_mul]

theorem cut_nonneg (n : ℕ) (s : ℝ) : 0 ≤ cut n s := chi_nonneg _
theorem cut_le_one (n : ℕ) (s : ℝ) : cut n s ≤ 1 := chi_le_one _

theorem cutD_nonneg (n : ℕ) (s : ℝ) : 0 ≤ cutD n s :=
  mul_nonneg (chiD_nonneg _) (by positivity)

theorem cut_pos (n : ℕ) {s : ℝ} (h₁ : 1 / ((n : ℝ) + 1) < s)
    (h₂ : s < 2 / ((n : ℝ) + 1)) : 0 < cut n s :=
  chi_pos ((div_lt_iff₀' (by positivity)).mp h₁) ((lt_div_iff₀' (by positivity)).mp h₂)

theorem cut_lt_one (n : ℕ) {s : ℝ} (h₁ : 1 / ((n : ℝ) + 1) < s)
    (h₂ : s < 2 / ((n : ℝ) + 1)) : cut n s < 1 :=
  chi_lt_one ((div_lt_iff₀' (by positivity)).mp h₁) ((lt_div_iff₀' (by positivity)).mp h₂)

theorem cutD_pos (n : ℕ) {s : ℝ} (h₁ : 1 / ((n : ℝ) + 1) < s)
    (h₂ : s < 2 / ((n : ℝ) + 1)) : 0 < cutD n s :=
  mul_pos (chiD_pos ((div_lt_iff₀' (by positivity)).mp h₁)
    ((lt_div_iff₀' (by positivity)).mp h₂)) (by positivity)

theorem cutD_bound_all (n : ℕ) (s : ℝ) : s * cutD n s ≤ 4 := by
  rw [cutD, ← mul_assoc, mul_comm _ ((n : ℝ) + 1), ← mul_assoc]
  exact chiD_bound _

theorem cutD_bound (n : ℕ) {s : ℝ} (_h : 0 ≤ s) : s * cutD n s ≤ 4 :=
  cutD_bound_all n s

theorem eventually_threshold {s : ℝ} (hs : 0 < s) :
    ∀ᶠ n : ℕ in atTop, 2 / ((n : ℝ) + 1) ≤ s := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / s)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_le_iff₀' (by positivity), ← div_le_iff₀ hs]
  linarith only [hN, hn']

theorem eventually_cut_one {s : ℝ} (hs : 0 < s) : ∀ᶠ n : ℕ in atTop, cut n s = 1 :=
  (eventually_threshold hs).mono fun n h => cut_one n h

theorem eventually_cutD_zero {s : ℝ} (hs : 0 < s) : ∀ᶠ n : ℕ in atTop, cutD n s = 0 :=
  (eventually_threshold hs).mono fun n h => cutD_zero_right n h

/-! ## Support and endpoint formulas used by the flux identity -/

theorem chiD_pos_iff {s : ℝ} : 0 < chiD s ↔ 1 < s ∧ s < 2 := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => chiD_pos h.1 h.2⟩
  · exact lt_of_not_ge fun hs => h.ne (chiD_zero_left hs).symm
  · exact lt_of_not_ge fun hs => h.ne (chiD_zero_right hs).symm

theorem cutD_pos_iff (n : ℕ) {s : ℝ} :
    0 < cutD n s ↔ 1 / ((n : ℝ) + 1) < s ∧ s < 2 / ((n : ℝ) + 1) := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => cutD_pos n h.1 h.2⟩
  · exact lt_of_not_ge fun hs => h.ne (cutD_zero_left n hs).symm
  · exact lt_of_not_ge fun hs => h.ne (cutD_zero_right n hs).symm

theorem cutD_ne_zero_iff (n : ℕ) {s : ℝ} :
    cutD n s ≠ 0 ↔ 1 / ((n : ℝ) + 1) < s ∧ s < 2 / ((n : ℝ) + 1) := by
  rw [← cutD_pos_iff]
  exact ⟨fun h => lt_of_le_of_ne (cutD_nonneg n s) (Ne.symm h), fun h => h.ne'⟩

theorem cut_pos_iff (n : ℕ) {s : ℝ} : 0 < cut n s ↔ 1 / ((n : ℝ) + 1) < s := by
  refine ⟨fun h => lt_of_not_ge fun hs => h.ne (cut_zero n hs).symm, fun h => ?_⟩
  rcases le_or_gt (2 / ((n : ℝ) + 1)) s with hs | hs
  · rw [cut_one n hs]; exact zero_lt_one
  exact cut_pos n h hs

theorem cut_lt_one_iff (n : ℕ) {s : ℝ} : cut n s < 1 ↔ s < 2 / ((n : ℝ) + 1) := by
  refine ⟨fun h => lt_of_not_ge fun hs => h.ne (cut_one n hs), fun h => ?_⟩
  rcases le_or_gt s (1 / ((n : ℝ) + 1)) with hs | hs
  · rw [cut_zero n hs]; exact zero_lt_one
  exact cut_lt_one n hs h

theorem cutD_abs_bound (n : ℕ) (s : ℝ) : |s * cutD n s| ≤ 4 := by
  rcases le_or_gt s 0 with h | h
  · rw [cutD_zero_left n (h.trans (by positivity)), mul_zero, abs_zero]
    norm_num
  rw [abs_of_nonneg (mul_nonneg h.le (cutD_nonneg n s))]
  exact cutD_bound_all n s

theorem eventually_cutD_zero_all (s : ℝ) : ∀ᶠ n : ℕ in atTop, cutD n s = 0 := by
  rcases le_or_gt s 0 with h | h
  · exact Eventually.of_forall fun n => cutD_zero_left n (h.trans (by positivity))
  exact eventually_cutD_zero h

end FPW.Flow
