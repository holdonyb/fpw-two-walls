import FPW.Prelude

/-!
# PI525 §1.3. Paired Fourier modes in the projected shape derivative

The index `n` starts at zero. The physical pair is ±(n+1), with radial orders
n+2 and n. Both the input and the output pair have their exponential weights
already absorbed. The second output has been conjugated. Consequently the
two matrices in these coordinates are complex linear, even though the map
on the original coefficients is only real linear.

The Hankel information needed below is separated from the matrix argument.
-/

noncomputable section

open Filter Topology ComplexConjugate

namespace FPW.ModeBlock

abbrev Pair := ℂ × ℂ

/-- Two rows in the sup norm on a pair of Fourier coefficients. -/
def mat (a b c d : ℂ) : Pair →L[ℂ] Pair :=
  let p := ContinuousLinearMap.fst ℂ ℂ ℂ
  let q := ContinuousLinearMap.snd ℂ ℂ ℂ
  (a • p + b • q).prod (c • p + d • q)

theorem mat_apply (a b c d : ℂ) (z : Pair) :
    mat a b c d z = (a * z.1 + b * z.2, c * z.1 + d * z.2) := rfl

/-- Cramer's rule. We prove both identities before using the inverse. -/
def invMat (a b c d : ℂ) : Pair →L[ℂ] Pair :=
  mat (d / (a * d - b * c)) (-b / (a * d - b * c))
    (-c / (a * d - b * c)) (a / (a * d - b * c))

theorem invMat_mat {a b c d : ℂ} (h : a * d - b * c ≠ 0) (z : Pair) :
    invMat a b c d (mat a b c d z) = z := by
  apply Prod.ext <;>
    simp only [invMat, mat_apply, div_mul_eq_mul_div, ← add_div] <;>
    apply (div_eq_iff h).mpr <;> ring

theorem mat_invMat {a b c d : ℂ} (h : a * d - b * c ≠ 0) (z : Pair) :
    mat a b c d (invMat a b c d z) = z := by
  apply Prod.ext <;>
    simp only [invMat, mat_apply, div_mul_eq_mul_div, ← mul_div_assoc, ← add_div] <;>
    apply (div_eq_iff h).mpr <;> ring

def matEquiv {a b c d : ℂ} (h : a * d - b * c ≠ 0) : Pair ≃L[ℂ] Pair where
  toLinearEquiv :=
    { (mat a b c d).toLinearMap with
      invFun := invMat a b c d
      left_inv := invMat_mat h
      right_inv := mat_invMat h }
  continuous_toFun := (mat a b c d).continuous
  continuous_invFun := (invMat a b c d).continuous

theorem mat_norm_le (a b c d : ℂ) :
    ‖mat a b c d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro z
  have hrow (p q : ℂ) : ‖p * z.1 + q * z.2‖ ≤ (‖p‖ + ‖q‖) * ‖z‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, add_mul, Prod.norm_def]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _))
  rw [mat_apply, Prod.norm_def]
  apply max_le
  · exact (hrow a b).trans (mul_le_mul_of_nonneg_right
      (by linarith [norm_nonneg c, norm_nonneg d]) (norm_nonneg _))
  · exact (hrow c d).trans (mul_le_mul_of_nonneg_right
      (by linarith [norm_nonneg a, norm_nonneg b]) (norm_nonneg _))

theorem invMat_norm_le (a b c d : ℂ) :
    ‖invMat a b c d‖ ≤ (‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) / ‖a * d - b * c‖ := by
  unfold invMat
  refine (mat_norm_le _ _ _ _).trans ?_
  simp only [norm_div, norm_neg]
  exact le_of_eq (by ring)

/-- Uniform bounds apply to both directions, in operator norm. -/
def Uniform (E : ℕ → Pair ≃L[ℂ] Pair) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ n, ‖(E n).toContinuousLinearMap‖ ≤ K ∧
    ‖(E n).symm.toContinuousLinearMap‖ ≤ K

/-- Recover a global bound from a limit. This also accounts for the finite prefix. -/
theorem uniform_upper {f : ℕ → ℝ} {r : ℝ} (h : Tendsto f atTop (𝓝 r)) :
    ∃ K : ℝ, 0 < K ∧ ∀ n, f n ≤ K := by
  obtain ⟨M, hM⟩ := h.bddAbove_range
  exact ⟨max 1 M, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun n => le_trans (hM (Set.mem_range_self n)) (le_max_right _ _)⟩

/-- A positive limit alone does not control the finitely many low modes.
Here positivity at every index supplies that missing hypothesis. -/
theorem uniform_lower {f : ℕ → ℝ} {r : ℝ}
    (hf : ∀ n, 0 < f n) (h : Tendsto f atTop (𝓝 r)) (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n, δ ≤ f n := by
  obtain ⟨M, hM, hm⟩ := uniform_upper (h.inv₀ hr.ne')
  refine ⟨M⁻¹, inv_pos.mpr hM, fun n => ?_⟩
  have hn : (f n)⁻¹ ≤ M := hm n
  simpa only [one_div, inv_inv] using one_div_le_one_div_of_le (inv_pos.mpr (hf n)) hn

theorem uniform_matrices {a b c d : ℕ → ℂ} {f : ℕ → ℝ} {r : ℝ}
    (hdet : ∀ n, a n * d n - b n * c n ≠ 0)
    (hf : ∀ n, ‖a n‖ + ‖b n‖ + ‖c n‖ + ‖d n‖ ≤ f n)
    (hlim : Tendsto f atTop (𝓝 r))
    (hsep : ∃ δ : ℝ, 0 < δ ∧ ∀ n, δ ≤ ‖a n * d n - b n * c n‖) :
    Uniform (fun n => matEquiv (hdet n)) := by
  obtain ⟨δ, hδ, hsep'⟩ := hsep
  obtain ⟨M, hM, hu⟩ := uniform_upper hlim
  refine ⟨max M (M / δ), hM.trans_le (le_max_left _ _), fun n => ?_⟩
  have hbound := (hf n).trans (hu n)
  constructor
  · exact ((mat_norm_le _ _ _ _).trans hbound).trans (le_max_left _ _)
  · refine (invMat_norm_le _ _ _ _).trans (le_trans ?_ (le_max_right _ _))
    exact div_le_div₀ hM.le hbound hδ (hsep' n)


/-! ## Coordinates of the two boundary displacements -/

/-- Exponential factor at frequency j. -/
def scale (L : ℝ) (j : ℕ) : ℝ := Real.exp (j * L)

theorem scale_pos (L : ℝ) (j : ℕ) : 0 < scale L j := Real.exp_pos _

theorem scale_succ (L : ℝ) (j : ℕ) :
    scale L (j + 1) = Real.exp L * scale L j := by
  unfold scale
  rw [← Real.exp_add, Nat.cast_add, Nat.cast_one]
  congr 1
  ring

/-- The small off-diagonal factor exp(-2(n+1)L). -/
def damp (L : ℝ) (n : ℕ) : ℝ := Real.exp (-2 * L) ^ (n + 1)

theorem damp_scale_sq (L : ℝ) (n : ℕ) : damp L n * scale L (n+1) ^ 2 = 1 := by
  unfold damp scale
  rw [← Real.exp_nat_mul, sq, ← Real.exp_add, ← Real.exp_add]
  convert Real.exp_zero using 2
  ring

theorem damp_lt_one {L : ℝ} (hL : 0 < L) (n : ℕ) : damp L n < 1 :=
  pow_lt_one₀ (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith)) (Nat.succ_ne_zero n)

theorem damp_limit {L : ℝ} (hL : 0 < L) :
    Tendsto (damp L) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-2 * L)).le
    (Real.exp_lt_one_iff.mpr (by linarith))).comp (tendsto_add_atTop_nat 1)

theorem wall_det_ne {L : ℝ} (hL : 0 < L) (n : ℕ) :
    (1/2 : ℂ) * (1/2) - (damp L n : ℂ) / 2 * (1/2) ≠ 0 := by
  have hd : (damp L n : ℂ) ≠ 1 := by
    simpa only [Complex.ofReal_one] using
      (Complex.ofReal_injective.ne (damp_lt_one hL n).ne)
  intro h
  apply hd
  exact sub_eq_zero.mp (by
    calc
      (damp L n : ℂ) - 1 =
          -4 * ((1/2 : ℂ) * (1/2) - (damp L n : ℂ) / 2 * (1/2)) := by ring
      _ = 0 := by rw [h, mul_zero])

/-- (conj g_{-m}, exp(2mL) g_m) ↔ (h_m, exp(mL) l_m), m=n+1. -/
def wall {L : ℝ} (hL : 0 < L) (n : ℕ) : Pair ≃L[ℂ] Pair :=
  matEquiv (wall_det_ne hL n)

theorem wall_apply {L : ℝ} (hL : 0 < L) (n : ℕ) (z : Pair) :
    wall hL n z = ((z.1 + (damp L n : ℂ) * z.2) / 2, (z.1 + z.2) / 2) := by
  change mat _ _ _ _ z = _
  rw [mat_apply]
  apply Prod.ext <;> dsimp only <;> ring

theorem wall_symm_apply {L : ℝ} (hL : 0 < L) (n : ℕ) (w : Pair) :
    (wall hL n).symm w =
      (2 * (w.1 - (damp L n : ℂ) * w.2) / (1 - (damp L n : ℂ)),
       2 * (w.2 - w.1) / (1 - (damp L n : ℂ))) := by
  have hd : (1 : ℂ) - (damp L n : ℂ) ≠ 0 := sub_ne_zero.mpr (by
    simpa only [Complex.ofReal_one] using
      Complex.ofReal_injective.ne (damp_lt_one hL n).ne')
  apply (wall hL n).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, wall_apply]
  apply Prod.ext <;> dsimp only <;> field_simp [hd] <;> ring

theorem wall_uniform {L : ℝ} (hL : 0 < L) : Uniform (wall hL) := by
  have ht := (damp_limit hL).ofReal
  have hc : Tendsto (fun _ : ℕ => (1/2 : ℂ)) atTop (𝓝 (1/2)) := tendsto_const_nhds
  have hp := ht.div_const (2 : ℂ)
  have hdet := ((hc.mul hc).sub (hp.mul hc)).norm
  have hlim := ((hc.norm.add hp.norm).add hc.norm).add hc.norm
  refine uniform_matrices (a := fun _ => 1/2) (b := fun n => (damp L n : ℂ) / 2)
    (c := fun _ => 1/2) (d := fun _ => 1/2) (wall_det_ne hL) (fun _ => le_rfl) hlim ?_
  refine uniform_lower (fun n => norm_pos_iff.mpr (wall_det_ne hL n)) hdet ?_
  rw [Complex.ofReal_zero, zero_div, zero_mul, sub_zero]
  exact norm_pos_iff.mpr (mul_ne_zero (by simp) (by simp))


/-! ## Equation (5) in paired coordinates -/

/-- Strict Nicholson order inequality for the transfer ratios. -/
def StrictRatios (R : ℕ → ℂ) : Prop := ∀ j, ‖R (j + 1)‖ < ‖R j‖

/-- Only the moduli need to have the normalized large-order limit. -/
def ScaledLimit (L : ℝ) (R : ℕ → ℂ) : Prop :=
  Tendsto (fun j => scale L j * ‖R j‖) atTop (𝓝 1)

theorem scaledLimit_of_complex {L : ℝ} {R : ℕ → ℂ}
    (h : Tendsto (fun j => (scale L j : ℂ) * R j) atTop (𝓝 1)) :
    ScaledLimit L R := by
  simpa only [ScaledLimit, norm_one, norm_mul, Complex.norm_of_nonneg (scale_pos _ _).le] using
    h.norm

/-- Entry in the positive mode. -/
def posEntry (L C : ℝ) (R : ℕ → ℂ) (n : ℕ) : ℂ :=
  -(C : ℂ) * (scale L (n+1) : ℂ) * R (n+2)

/-- Entry in the conjugated negative mode, including order zero when n=0. -/
def negEntry (L C : ℝ) (R : ℕ → ℂ) (n : ℕ) : ℂ :=
  -(C : ℂ) * (scale L (n+1) : ℂ) * conj (R n)

section
variable {L C b : ℝ} {R : ℕ → ℂ}

theorem posEntry_norm (L C : ℝ) (R : ℕ → ℂ) (n : ℕ) :
    ‖posEntry L C R n‖ = ‖(C : ℂ)‖ * scale L (n+1) * ‖R (n+2)‖ := by
  rw [posEntry, norm_mul, norm_mul, norm_neg, Complex.norm_of_nonneg (scale_pos _ _).le]

theorem negEntry_norm (L C : ℝ) (R : ℕ → ℂ) (n : ℕ) :
    ‖negEntry L C R n‖ = ‖(C : ℂ)‖ * scale L (n+1) * ‖R n‖ := by
  rw [negEntry, norm_mul, norm_mul, norm_neg, Complex.norm_of_nonneg (scale_pos _ _).le,
    Complex.norm_conj]

theorem posEntry_limit (C : ℝ) (hR : ScaledLimit L R) :
    Tendsto (fun n => ‖posEntry L C R n‖) atTop (𝓝 (‖(C : ℂ)‖ * Real.exp (-L))) := by
  unfold ScaledLimit at hR
  have hs := hR.comp (tendsto_add_atTop_nat 2)
  have hh := hs.const_mul (‖(C : ℂ)‖ * Real.exp (-L))
  rw [mul_one] at hh
  refine hh.congr' (Eventually.of_forall ?_)
  intro n
  change ‖(C : ℂ)‖ * Real.exp (-L) * (scale L (n+2) * ‖R (n+2)‖) = ‖posEntry L C R n‖
  rw [posEntry_norm, scale_succ L (n+1), Real.exp_neg]
  field_simp [Real.exp_ne_zero]

theorem negEntry_limit (C : ℝ) (hR : ScaledLimit L R) :
    Tendsto (fun n => ‖negEntry L C R n‖) atTop (𝓝 (‖(C : ℂ)‖ * Real.exp L)) := by
  unfold ScaledLimit at hR
  have hh := hR.const_mul (‖(C : ℂ)‖ * Real.exp L)
  rw [mul_one] at hh
  refine hh.congr' (Eventually.of_forall ?_)
  intro n
  change ‖(C : ℂ)‖ * Real.exp L * (scale L n * ‖R n‖) = ‖negEntry L C R n‖
  rw [negEntry_norm, scale_succ]
  ring

theorem entries_strict (L : ℝ) (hC : C ≠ 0) (hs : StrictRatios R) (n : ℕ) :
    ‖posEntry L C R n‖ < ‖negEntry L C R n‖ := by
  rw [posEntry_norm, negEntry_norm]
  exact mul_lt_mul_of_pos_left ((hs (n+1)).trans (hs n))
    (mul_pos (norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr hC)) (scale_pos _ _))

theorem entries_separated (hL : 0 < L) (hC : C ≠ 0) (hs : StrictRatios R)
    (hR : ScaledLimit L R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n, δ ≤ ‖negEntry L C R n - posEntry L C R n‖ := by
  have hgap := (negEntry_limit C hR).sub (posEntry_limit C hR)
  have hpos : 0 < ‖(C : ℂ)‖ * Real.exp L - ‖(C : ℂ)‖ * Real.exp (-L) :=
    sub_pos.mpr (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith))
      (norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr hC)))
  obtain ⟨δ, hδ, hmin⟩ := uniform_lower
    (fun n => sub_pos.mpr (entries_strict L hC hs n)) hgap hpos
  exact ⟨δ, hδ, fun n => (hmin n).trans (norm_sub_norm_le _ _)⟩

theorem shell_det_ne (L : ℝ) (hb : b ≠ 0) (hC : C ≠ 0) (hs : StrictRatios R) (n : ℕ) :
    posEntry L C R n * (b : ℂ) - (b : ℂ) * negEntry L C R n ≠ 0 := by
  rw [mul_comm (b : ℂ), ← sub_mul]
  exact mul_ne_zero (sub_ne_zero.mpr
    (fun h => (entries_strict L hC hs n).ne (congrArg norm h))) (Complex.ofReal_ne_zero.mpr hb)

/-- (h_m, exp(mL) l_m) ↔ exp(mL) (δF_m, conj δF_{-m}). -/
def shell (L : ℝ) (hb : b ≠ 0) (hC : C ≠ 0) (hs : StrictRatios R) (n : ℕ) :
    Pair ≃L[ℂ] Pair :=
  matEquiv (shell_det_ne L hb hC hs n)

theorem shell_apply (L : ℝ) (hb : b ≠ 0) (hC : C ≠ 0) (hs : StrictRatios R)
    (n : ℕ) (w : Pair) :
    shell L hb hC hs n w =
      (posEntry L C R n * w.1 + (b : ℂ) * w.2,
       negEntry L C R n * w.1 + (b : ℂ) * w.2) := rfl

theorem shell_uniform (hL : 0 < L) (hb : b ≠ 0) (hC : C ≠ 0) (hs : StrictRatios R)
    (hR : ScaledLimit L R) : Uniform (shell L hb hC hs) := by
  have hc : Tendsto (fun _ : ℕ => ‖(b : ℂ)‖) atTop (𝓝 ‖(b : ℂ)‖) := tendsto_const_nhds
  have hlim := (((posEntry_limit C hR).add hc).add (negEntry_limit C hR)).add hc
  refine uniform_matrices (a := posEntry L C R) (b := fun _ => (b : ℂ))
    (c := negEntry L C R) (d := fun _ => (b : ℂ)) (shell_det_ne L hb hC hs)
    (fun _ => le_rfl) hlim ?_
  obtain ⟨δ, hδ, hsep⟩ := entries_separated hL hC hs hR
  have hb' := norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr hb)
  refine ⟨δ * ‖(b : ℂ)‖, mul_pos hδ hb', fun n => ?_⟩
  rw [mul_comm (b : ℂ), ← sub_mul, norm_mul, norm_sub_rev]
  exact mul_le_mul_of_nonneg_right (hsep n) hb'.le
end


/-! ## The composite block, with signs and conjugations in the original chart -/

theorem Uniform.trans {E F : ℕ → Pair ≃L[ℂ] Pair} (he : Uniform E) (hf : Uniform F) :
    Uniform (fun n => (E n).trans (F n)) := by
  obtain ⟨A,hA,hE⟩ := he
  obtain ⟨B,hB,hF⟩ := hf
  refine ⟨B * A, mul_pos hB hA, fun n => ?_⟩
  constructor
  · exact (ContinuousLinearMap.opNorm_comp_le
      (F n).toContinuousLinearMap (E n).toContinuousLinearMap).trans
      (mul_le_mul (hF n).1 (hE n).1 (norm_nonneg _) hB.le)
  · rw [mul_comm B A]
    exact (ContinuousLinearMap.opNorm_comp_le
      (E n).symm.toContinuousLinearMap (F n).symm.toContinuousLinearMap).trans
      (mul_le_mul (hE n).2 (hF n).2 (norm_nonneg _) hA.le)

section
variable {L C b : ℝ} {R : ℕ → ℂ}

/-- Projected shape derivative in the scaled pair coordinates. -/
def paired (hL : 0 < L) (hb : b ≠ 0) (hC : C ≠ 0) (hs : StrictRatios R)
    (n : ℕ) : Pair ≃L[ℂ] Pair :=
  (wall hL n).trans (shell L hb hC hs n)

theorem paired_uniform (hL : 0 < L) (hb : b ≠ 0) (hC : C ≠ 0) (hs : StrictRatios R)
    (hR : ScaledLimit L R) : Uniform (paired hL hb hC hs) :=
  (wall_uniform hL).trans (shell_uniform hL hb hC hs hR)

/-- Input order is (g_m, g_{-m}) and S = exp(m L). -/
def packInput (S : ℝ) (z : Pair) : Pair :=
  (conj z.2, (S : ℂ)^2 * z.1)

def packOutput (S : ℝ) (z : Pair) : Pair :=
  ((S : ℂ) * z.1, (S : ℂ) * conj z.2)

/-- Positive coefficients of the two real parts, before rescaling. -/
def displacements (S : ℝ) (g : Pair) : Pair :=
  ((g.1 + conj g.2) / 2, ((S : ℂ) * g.1 + conj g.2 / (S : ℂ)) / 2)

/-- Both unscaled outputs of (5) from (h_m,l_m). Negative coefficients
are the conjugates of the positive ones only for the real displacements. -/
def formulaFive (b C : ℝ) (R : ℕ → ℂ) (n : ℕ) (w : Pair) : Pair :=
  ((b : ℂ) * w.2 - (C : ℂ) * R (n+2) * w.1,
   (b : ℂ) * conj w.2 - (C : ℂ) * R n * conj w.1)

theorem packed_wall (hL : 0 < L) (n : ℕ) (g : Pair) :
    wall hL n (packInput (scale L (n+1)) g) =
      ((displacements (scale L (n+1)) g).1,
       (scale L (n+1) : ℂ) * (displacements (scale L (n+1)) g).2) := by
  have hd : (damp L n : ℂ) * (scale L (n+1) : ℂ)^2 = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, damp_scale_sq, Complex.ofReal_one]
  have hs : (scale L (n+1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (scale_pos _ _).ne'
  rw [wall_apply]
  apply Prod.ext <;> dsimp only [packInput, displacements]
  · rw [← mul_assoc, hd, one_mul, add_comm]
  · field_simp [hs]
    ring

/-- This identity verifies the order shift, sign, exponential factors
and conjugation against the raw positive and negative mode equations. -/
theorem paired_formulaFive (hL : 0 < L) (hb : b ≠ 0) (hC : C ≠ 0)
    (hs : StrictRatios R) (n : ℕ) (g : Pair) :
    paired hL hb hC hs n (packInput (scale L (n+1)) g) =
      packOutput (scale L (n+1))
        (formulaFive b C R n (displacements (scale L (n+1)) g)) := by
  change shell L hb hC hs n (wall hL n _) = _
  rw [packed_wall, shell_apply]
  apply Prod.ext <;>
    simp only [packOutput, formulaFive, posEntry, negEntry, map_sub, map_mul,
      Complex.conj_ofReal, starRingEnd_self_apply] <;> ring
end


/-! ## Real linear charts for the raw coefficients -/

def inputChart {S : ℝ} (hS : S ≠ 0) : Pair ≃L[ℝ] Pair where
  toFun := packInput S
  invFun x := (x.2 / (S : ℂ)^2, conj x.1)
  map_add' z w := by simp [packInput, mul_add]
  map_smul' r z := by
    simp [packInput, Complex.real_smul]
    ring
  left_inv z := by simp [packInput, hS]
  right_inv x := by
    simp [packInput, mul_div_cancel₀ _ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hS))]
  continuous_toFun := by unfold packInput; fun_prop
  continuous_invFun := by fun_prop

def outputChart {S : ℝ} (hS : S ≠ 0) : Pair ≃L[ℝ] Pair where
  toFun := packOutput S
  invFun x := (x.1 / (S : ℂ), conj (x.2 / (S : ℂ)))
  map_add' z w := by simp [packOutput, mul_add]
  map_smul' r z := by
    simp [packOutput, Complex.real_smul]
    constructor <;> ring
  left_inv z := by simp [packOutput, hS]
  right_inv x := by
    simp [packOutput, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hS)]
  continuous_toFun := by unfold packOutput; fun_prop
  continuous_invFun := by fun_prop

section
variable {L C b : ℝ} {R : ℕ → ℂ}

/-- Before either packing, each pair has a real linear continuous inverse.
Uniform bounds across n are taken in the packed charts, not in these raw ones. -/
def rawEquiv (hL : 0 < L) (hb : b ≠ 0) (hC : C ≠ 0) (hs : StrictRatios R)
    (n : ℕ) : Pair ≃L[ℝ] Pair :=
  (inputChart (scale_pos L (n+1)).ne').trans
    (((paired hL hb hC hs n).restrictScalars ℝ).trans
      (outputChart (scale_pos L (n+1)).ne').symm)

theorem rawEquiv_apply (hL : 0 < L) (hb : b ≠ 0) (hC : C ≠ 0)
    (hs : StrictRatios R) (n : ℕ) (g : Pair) :
    rawEquiv hL hb hC hs n g =
      formulaFive b C R n (displacements (scale L (n+1)) g) := by
  apply (outputChart (scale_pos L (n+1)).ne').injective
  change outputChart _ ((outputChart (scale_pos L (n+1)).ne').symm
    (paired hL hb hC hs n (packInput (scale L (n+1)) g))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact paired_formulaFive hL hb hC hs n g
end


/-! ## The mean and the unique omitted scalar -/

/-- Algebraic consequence of the two Wronskian evaluations at J₁(a)=J₁(b)=0.
The common nonzero value of r J₁'(r) Y₁(r) is denoted by k. -/
theorem wronskian_ratio {a b ja jb ya yb k : ℝ} (hk : k ≠ 0)
    (ha : a * ja * ya = k) (hb : b * jb * yb = k) :
    (yb : ℂ) / (ya : ℂ) = (((a * ja / jb) / b : ℝ) : ℂ) := by
  have hya : ya ≠ 0 := right_ne_zero_of_mul (ha.trans_ne hk)
  have hbj : b * jb ≠ 0 := left_ne_zero_of_mul (hb.trans_ne hk)
  have hb' := left_ne_zero_of_mul hbj
  have hjb := right_ne_zero_of_mul hbj
  rw [← Complex.ofReal_div]
  apply congrArg Complex.ofReal
  field_simp [hya, hb', hjb]
  exact (by linarith only [ha, hb])

def meanCoeff (b C : ℝ) : ℝ := b * (1 - (C/b)^2)

section
variable {b C : ℝ} {R : ℕ → ℂ}

theorem meanCoeff_pos (hb : 0 < b) (hid : R 1 = ((C / b : ℝ) : ℂ))
    (hr : ‖R 1‖ < 1) : 0 < meanCoeff b C := by
  rw [hid, Complex.norm_real, Real.norm_eq_abs] at hr
  obtain ⟨hlo,hhi⟩ := abs_lt.mp hr
  unfold meanCoeff
  apply mul_pos hb
  rw [show 1 - (C / b)^2 = (1 - C / b) * (1 + C / b) by ring]
  exact mul_pos (sub_pos.mpr hhi) (by linarith)

theorem C_ne_zero (hs : StrictRatios R) (hid : R 1 = ((C / b : ℝ) : ℂ)) : C ≠ 0 := by
  intro h
  have hpos := lt_of_le_of_lt (norm_nonneg _) (hs 1)
  rw [hid, h, zero_div, Complex.ofReal_zero, norm_zero] at hpos
  exact lt_irrefl _ hpos

/-- The gauge is real at the zero mode. -/
def mean (hb : 0 < b) (hid : R 1 = ((C / b : ℝ) : ℂ)) (hr : ‖R 1‖ < 1) :
    ℝ ≃L[ℝ] ℝ where
  toFun x := meanCoeff b C * x
  invFun y := y / meanCoeff b C
  map_add' _ _ := mul_add _ _ _
  map_smul' r x := by
    simp only [RingHom.id_apply, smul_eq_mul]
    ring
  left_inv x := by
    exact mul_div_cancel_left₀ _ (meanCoeff_pos hb hid hr).ne'
  right_inv y := by
    exact mul_div_cancel₀ _ (meanCoeff_pos hb hid hr).ne'
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def meanRaw (b C : ℝ) (R : ℕ → ℂ) (x : ℝ) : ℂ :=
  (b : ℂ) * x - (C : ℂ) * R 1 * x

theorem mean_formulaFive (hb : 0 < b) (hid : R 1 = ((C / b : ℝ) : ℂ))
    (hr : ‖R 1‖ < 1) (x : ℝ) :
    meanRaw b C R x = (mean hb hid hr x : ℂ) := by
  change meanRaw b C R x = ((meanCoeff b C * x : ℝ) : ℂ)
  unfold meanRaw meanCoeff
  rw [hid, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub]
  apply congrArg Complex.ofReal
  field_simp [hb.ne']

theorem mean_range (hb : 0 < b) (hid : R 1 = ((C / b : ℝ) : ℂ))
    (hr : ‖R 1‖ < 1) : Set.range (meanRaw b C R) = {z : ℂ | z.im = 0} := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    change (meanRaw b C R x).im = 0
    rw [mean_formulaFive hb hid hr, Complex.ofReal_im]
  · intro hz
    refine ⟨(mean hb hid hr).symm z.re, ?_⟩
    rw [mean_formulaFive hb hid hr, ContinuousLinearEquiv.apply_symm_apply]
    exact Complex.ext rfl (Eq.symm hz)
end


/-! ## Weighted square summability

The Sobolev weight may be chosen independently of the blocks. Using the sup
norm on each pair instead of the Euclidean norm changes squares by at most
a factor of two, uniformly in the order.
-/

theorem pair_sq_bounds (x : Pair) :
    ‖x‖^2 ≤ ‖x.1‖^2 + ‖x.2‖^2 ∧ ‖x.1‖^2 + ‖x.2‖^2 ≤ 2 * ‖x‖^2 := by
  rw [Prod.norm_def]
  rcases le_total ‖x.1‖ ‖x.2‖ with h | h
  · rw [max_eq_right h]
    constructor <;> linarith [sq_nonneg ‖x.1‖, pow_le_pow_left₀ (norm_nonneg _) h 2]
  · rw [max_eq_left h]
    constructor <;> linarith [sq_nonneg ‖x.2‖, pow_le_pow_left₀ (norm_nonneg _) h 2]

def Weighted (w : ℕ → ℝ) (x : ℕ → Pair) : Prop :=
  Summable (fun n => (w n * ‖x n‖)^2)

theorem weighted_bound {E : ℕ → Pair ≃L[ℂ] Pair} {K : ℝ}
    (hE : ∀ n, ‖(E n).toContinuousLinearMap‖ ≤ K)
    {w : ℕ → ℝ} {x : ℕ → Pair} (hx : Weighted w x) :
    Weighted w (fun n => E n (x n)) ∧
    (∑' n, (w n * ‖E n (x n)‖)^2) ≤ K^2 * (∑' n, (w n * ‖x n‖)^2) := by
  have hterm (n : ℕ) : (w n * ‖E n (x n)‖)^2 ≤ K^2 * (w n * ‖x n‖)^2 := by
    have hop : ‖E n (x n)‖ ≤ K * ‖x n‖ :=
      ((E n).toContinuousLinearMap.le_opNorm (x n)).trans
        (mul_le_mul_of_nonneg_right (hE n) (norm_nonneg _))
    calc
      _ = (w n)^2 * ‖E n (x n)‖^2 := mul_pow _ _ _
      _ ≤ (w n)^2 * (K * ‖x n‖)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hop 2) (sq_nonneg _)
      _ = _ := by ring
  unfold Weighted at hx
  have hs := hx.mul_left (K^2)
  have ht := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hterm hs
  exact ⟨ht, (ht.tsum_le_tsum hterm hs).trans_eq (tsum_mul_left)⟩

/-- The same constant controls the two infinite sums. -/
theorem Uniform.weighted {E : ℕ → Pair ≃L[ℂ] Pair} (hu : Uniform E) :
    ∃ K : ℝ, 0 < K ∧ ∀ (w : ℕ → ℝ) (x : ℕ → Pair), Weighted w x →
    (Weighted w (fun n => E n (x n)) ∧
      (∑' n, (w n * ‖E n (x n)‖)^2) ≤ K^2 * (∑' n, (w n * ‖x n‖)^2)) ∧
    (Weighted w (fun n => (E n).symm (x n)) ∧
      (∑' n, (w n * ‖(E n).symm (x n)‖)^2) ≤ K^2 * (∑' n, (w n * ‖x n‖)^2)) := by
  obtain ⟨K,hK,h⟩ := hu
  exact ⟨K,hK,fun _ _ hx =>
    ⟨weighted_bound (E := E) (fun n => (h n).1) hx,
     weighted_bound (E := fun n => (E n).symm) (fun n => (h n).2) hx⟩⟩

abbrev Coeffs (w : ℕ → ℝ) := {x : ℕ → Pair // Weighted w x}

def weightedEquiv {E : ℕ → Pair ≃L[ℂ] Pair} (hu : Uniform E) (w : ℕ → ℝ) :
    Coeffs w ≃ Coeffs w where
  toFun x := ⟨fun n => E n (x.1 n), by
    obtain ⟨K,_,h⟩ := hu.weighted
    exact (h _ _ x.2).1.1⟩
  invFun x := ⟨fun n => (E n).symm (x.1 n), by
    obtain ⟨K,_,h⟩ := hu.weighted
    exact (h _ _ x.2).2.1⟩
  left_inv x := Subtype.ext (funext (fun n => (E n).symm_apply_apply (x.1 n)))
  right_inv x := Subtype.ext (funext (fun n => (E n).apply_symm_apply (x.1 n)))

/-- In scaled coordinates, the full sequence map includes one real mean.
It does not assert any Hankel asymptotic or any PDE shape differentiability. -/
def projected {L b C : ℝ} {R : ℕ → ℂ} (hL : 0 < L) (hb : 0 < b)
    (hs : StrictRatios R) (hR : ScaledLimit L R)
    (hid : R 1 = ((C / b : ℝ) : ℂ)) (hr : ‖R 1‖ < 1)
    (w : ℕ → ℝ) : (ℝ × Coeffs w) ≃ (ℝ × Coeffs w) :=
  Equiv.prodCongr (mean hb hid hr).toEquiv
    (weightedEquiv (paired_uniform hL hb.ne' (C_ne_zero hs hid) hs hR) w)


/-- The exact two-end input weight is the packed square sum times a
factor between one and two for S = exp(mL) ≥ 1. -/
theorem packInput_endpoints {S : ℝ} (hS : 0 < S) (g : Pair) :
    (1 + S^4) * ‖g.1‖^2 + (1 + (S⁻¹)^4) * ‖g.2‖^2 =
      (1 + (S⁻¹)^4) * (‖(packInput S g).1‖^2 + ‖(packInput S g).2‖^2) := by
  simp only [packInput, Complex.norm_conj, norm_mul, norm_pow, Complex.norm_of_nonneg hS.le]
  field_simp [hS.ne']
  ring

theorem packInput_bounds {S : ℝ} (hS : 1 ≤ S) (g : Pair) :
    ‖packInput S g‖^2 ≤ (1 + S^4) * ‖g.1‖^2 + (1 + (S⁻¹)^4) * ‖g.2‖^2 ∧
    (1 + S^4) * ‖g.1‖^2 + (1 + (S⁻¹)^4) * ‖g.2‖^2 ≤ 4 * ‖packInput S g‖^2 := by
  have hp : 0 < S := zero_lt_one.trans_le hS
  rw [packInput_endpoints hp]
  obtain ⟨hl,hu⟩ := pair_sq_bounds (packInput S g)
  have ht : (S⁻¹)^4 ≤ 1 := pow_le_one₀ (inv_pos.mpr hp).le (inv_le_one_of_one_le₀ hS)
  constructor
  · exact hl.trans (le_mul_of_one_le_left (by positivity) (by linarith [sq_nonneg ((S⁻¹)^2)]))
  · refine (mul_le_mul (show 1 + (S⁻¹)^4 ≤ 2 by linarith) hu (by positivity)
      (by norm_num)).trans ?_
    exact le_of_eq (by ring)

theorem packOutput_sq {S : ℝ} (hS : 0 ≤ S) (z : Pair) :
    ‖(packOutput S z).1‖^2 + ‖(packOutput S z).2‖^2 =
      S^2 * (‖z.1‖^2 + ‖z.2‖^2) := by
  simp only [packOutput, norm_mul, Complex.norm_of_nonneg hS, Complex.norm_conj]
  ring


/-- Pointwise real vector space structure on the weighted sequence domain. -/
def coeffSubmodule (w : ℕ → ℝ) : Submodule ℝ (ℕ → Pair) where
  carrier := {x | Weighted w x}
  zero_mem' := by simp [Weighted]
  add_mem' := by
    intro x y hx hy
    change Weighted w x at hx
    change Weighted w y at hy
    change Weighted w (x+y)
    unfold Weighted at *
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_
      ((hx.add hy).mul_left 2)
    intro n
    rw [Pi.add_apply, mul_pow]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (norm_nonneg _) (norm_add_le (x n) (y n)) 2) (sq_nonneg (w n))).trans ?_
    nlinarith only [sq_nonneg (w n * (‖x n‖ - ‖y n‖))]
  smul_mem' := by
    intro r x hx
    change Weighted w x at hx
    change Weighted w (r • x)
    unfold Weighted at *
    have hfun : (fun n => (w n * ‖(r • x) n‖)^2) =
        (fun n => ‖r‖^2 * (w n * ‖x n‖)^2) := by
      funext n
      rw [Pi.smul_apply, norm_smul]
      ring
    rw [hfun]
    exact hx.mul_left (‖r‖^2)

/-- Real linear lift of the projected bijection. Its weighted bounds are
given by Uniform.weighted applied to paired_uniform and the real mean. -/
def projectedLinear {L b C : ℝ} {R : ℕ → ℂ} (hL : 0 < L) (hb : 0 < b)
    (hs : StrictRatios R) (hR : ScaledLimit L R)
    (hid : R 1 = ((C / b : ℝ) : ℂ)) (hr : ‖R 1‖ < 1) (w : ℕ → ℝ) :
    (ℝ × coeffSubmodule w) ≃ₗ[ℝ] (ℝ × coeffSubmodule w) where
  toEquiv := projected hL hb hs hR hid hr w
  map_add' x y := by
    apply Prod.ext
    · exact (mean hb hid hr).map_add x.1 y.1
    · apply Subtype.ext
      funext n
      exact (paired hL hb.ne' (C_ne_zero hs hid) hs n).map_add (x.2.1 n) (y.2.1 n)
  map_smul' r x := by
    apply Prod.ext
    · exact (mean hb hid hr).map_smul r x.1
    · apply Subtype.ext
      funext n
      exact ((paired hL hb.ne' (C_ne_zero hs hid) hs n).restrictScalars ℝ).map_smul r (x.2.1 n)

end FPW.ModeBlock

