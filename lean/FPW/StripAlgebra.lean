import FPW.StripKernel
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# The weighted strip algebra

The packed coordinates are exactly the weighted Fourier coefficients in
`ℓ²(ℤ, C([0,T], ℂ))`. Outside the closed strip a representative is assigned zero.
No boundary extension is imposed on the functions in the strip norm.
-/

noncomputable section

open Set Filter Topology
open scoped ENNReal ComplexConjugate

namespace FPW

/-- The continuous coefficients, stored after multiplying by the weight. -/
abbrev StripPacked (T : ℝ) := lp (fun _ : ℤ => C(Icc (0 : ℝ) T, ℂ)) 2

/-- The order is indicated explicitly at the encoding and decoding maps. -/
theorem stripPacked_complete (T : ℝ) : CompleteSpace (StripPacked T) := inferInstance

theorem stripBracket_pos' (n : ℤ) : 0 < stripBracket n := by
  unfold stripBracket
  positivity

namespace StripPacked

variable {T : ℝ} {s : ℕ}

def weight (T : ℝ) (s : ℕ) (n : ℤ) (x : ℝ) : ℝ :=
  stripBracket n ^ s * stripWeight T (stripFreq n) x

theorem weight_pos (T : ℝ) (s : ℕ) (n : ℤ) (x : ℝ) : 0 < weight T s n x :=
  mul_pos (pow_pos (stripBracket_pos' n) _) (stripWeight_pos ..)

theorem weight_continuous (T : ℝ) (s : ℕ) (n : ℤ) : Continuous (weight T s n) := by
  unfold weight stripWeight stripDepth
  fun_prop

/-- The real-variable representatives used by the Dirichlet inverse. -/
def raw (s : ℕ) (U : StripPacked T) (n : ℤ) (x : ℝ) : ℂ :=
  if hx : x ∈ Icc 0 T then (weight T s n x)⁻¹ • U n ⟨x, hx⟩ else 0

theorem raw_at (s : ℕ) (U : StripPacked T) (n : ℤ) {x : ℝ} (hx : x ∈ Icc 0 T) :
    raw s U n x = (weight T s n x)⁻¹ • U n ⟨x, hx⟩ := dif_pos hx

theorem raw_continuous (s : ℕ) (U : StripPacked T) (n : ℤ) :
    ContinuousOn (raw s U n) (Icc 0 T) := by
  apply continuousOn_iff_continuous_restrict.mpr
  have he : (Icc 0 T).restrict (raw s U n) =
      (fun x : Icc (0 : ℝ) T => (weight T s n x)⁻¹ • U n x) :=
    funext fun x => raw_at s U n x.2
  rw [he]
  have hc : Continuous (fun x : Icc (0 : ℝ) T => weight T s n x.1) :=
    (weight_continuous T s n).comp continuous_subtype_val
  exact (hc.inv₀ (fun x => (weight_pos T s n x.1).ne')).smul (U n).continuous

theorem raw_add (s : ℕ) (U V : StripPacked T) (n : ℤ) (x : ℝ) :
    raw s (U + V) n x = raw s U n x + raw s V n x := by
  by_cases hx : x ∈ Icc 0 T
  · rw [raw_at s _ _ hx, raw_at s _ _ hx, raw_at s _ _ hx]
    exact smul_add _ _ _
  · simp [raw, hx]

theorem raw_smul (s : ℕ) (c : ℂ) (U : StripPacked T) (n : ℤ) (x : ℝ) :
    raw s (c • U) n x = c * raw s U n x := by
  by_cases hx : x ∈ Icc 0 T
  · rw [raw_at s _ _ hx, raw_at s _ _ hx]
    exact smul_comm _ c _
  · simp [raw, hx]

theorem raw_ext (s : ℕ) {U V : StripPacked T}
    (h : ∀ n, ∀ x ∈ Icc 0 T, raw s U n x = raw s V n x) : U = V := by
  apply lp.ext
  funext n
  apply ContinuousMap.ext
  intro x
  have he := congrArg (fun z : ℂ => weight T s n x • z) (h n x x.2)
  simpa only [raw_at _ _ _ x.2, smul_inv_smul₀ (weight_pos T s n x).ne'] using he

private def mode {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 T)) (s : ℕ) (n : ℤ) :
    C(Icc (0 : ℝ) T, ℂ) :=
  ⟨fun x => weight T s n x • f x,
    ((weight_continuous T s n).comp continuous_subtype_val).smul hf.restrict⟩

private theorem mode_norm (hT : 0 < T) {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 T))
    (s : ℕ) (n : ℤ) :
    ‖mode hf s n‖ = stripBracket n ^ s * stripModeSup T (stripFreq n) f := by
  have hb := pow_pos (stripBracket_pos' n) s
  have hval (x : Icc (0 : ℝ) T) : ‖mode hf s n x‖ =
      stripBracket n ^ s * (stripWeight T (stripFreq n) x * ‖f x‖) := by
    change ‖weight T s n x • f x‖ = _
    rw [norm_smul, Real.norm_of_nonneg (weight_pos T s n x).le, weight, mul_assoc]
  apply le_antisymm
  · apply ((mode hf s n).norm_le
      (mul_nonneg hb.le (stripModeSup_nonneg hT _ hf))).mpr
    intro x
    rw [hval]
    exact mul_le_mul_of_nonneg_left (le_stripModeSup _ hf x.2) hb.le
  · apply (le_div_iff₀' hb).mp
    apply stripModeSup_le hT
    intro x hx
    apply (le_div_iff₀' hb).mpr
    rw [← hval ⟨x, hx⟩]
    exact (mode hf s n).norm_coe_le_norm _

private theorem m2 {f : ℤ → C(Icc (0 : ℝ) T, ℂ)} :
    Memℓp f 2 ↔ Summable (fun n => ‖f n‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (memℓp_gen_iff (p := 2) (f := f) (by norm_num))

/-- Embed any valid representative, ignoring its values off the interval. -/
def pack (hT : 0 < T) {f : ℤ → ℝ → ℂ} (hf : stripB T s f) : StripPacked T :=
  ⟨fun n => mode (hf.1 n) s n, m2.mpr (by
    simp only [mode_norm hT]
    exact hf.2)⟩

theorem raw_pack (hT : 0 < T) {f : ℤ → ℝ → ℂ} (hf : stripB T s f)
    (n : ℤ) {x : ℝ} (hx : x ∈ Icc 0 T) : raw s (pack hT hf) n x = f n x := by
  rw [raw_at _ _ _ hx]
  change (weight T s n x)⁻¹ • weight T s n x • f n x = _
  exact inv_smul_smul₀ (weight_pos T s n x).ne' _

theorem raw_column (hT : 0 < T) (s : ℕ) (U : StripPacked T) (n : ℤ) :
    stripColumn T s (raw s U) n = ‖U n‖ := by
  have he : mode (raw_continuous s U n) s n = U n := by
    apply ContinuousMap.ext
    intro x
    change weight T s n x • raw s U n x = _
    rw [raw_at _ _ _ x.2]
    exact smul_inv_smul₀ (weight_pos T s n x).ne' _
  exact (mode_norm hT (raw_continuous s U n) s n).symm.trans (congrArg norm he)

theorem raw_mem (hT : 0 < T) (s : ℕ) (U : StripPacked T) :
    stripB T s (raw s U) := by
  refine ⟨raw_continuous s U, ?_⟩
  simp only [raw_column hT]
  exact m2.mp (lp.memℓp U)

theorem pack_raw (hT : 0 < T) (s : ℕ) (U : StripPacked T) :
    pack hT (raw_mem hT s U) = U :=
  raw_ext s fun n _ hx => raw_pack hT _ n hx

theorem norm_eq (U : StripPacked T) :
    ‖U‖ = Real.sqrt (∑' n, ‖U n‖ ^ 2) := by
  have h : ‖U‖ ^ 2 = ∑' n, ‖U n‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.norm_rpow_eq_tsum (p := 2) (by norm_num) U
  rw [← h, Real.sqrt_sq (norm_nonneg U)]

theorem raw_norm (hT : 0 < T) (s : ℕ) (U : StripPacked T) :
    stripBNorm T s (raw s U) = ‖U‖ := by
  simp only [stripBNorm, raw_column hT, norm_eq U]

theorem pack_norm (hT : 0 < T) {f : ℤ → ℝ → ℂ} (hf : stripB T s f) :
    ‖pack hT hf‖ = stripBNorm T s f := by
  have hcol (n : ℤ) : ‖pack hT hf n‖ = stripColumn T s f n := mode_norm hT (hf.1 n) s n
  simp only [norm_eq (pack hT hf), stripBNorm, hcol]

end StripPacked

/-- Positive shape coefficient with the endpoint norm used in the wall data. -/
def shapeWeight (T : ℝ) (s : ℕ) (n : ℤ) : ℝ :=
  stripBracket n ^ s * Real.sqrt (1 + Real.exp ((n : ℝ) * T) ^ 2)

def shapeSize (T : ℝ) (s : ℕ) (u : ℤ → ℂ) : ℝ :=
  Real.sqrt (∑' n, (shapeWeight T s n * ‖u n‖) ^ 2)

def shapeData (T : ℝ) (s : ℕ) (u : ℤ → ℂ) : Prop :=
  Summable (fun n => (shapeWeight T s n * ‖u n‖) ^ 2)

/-- The derivative of the shifted Laurent series `a * exp ξ * u(ξ)`. -/
def stripLaurentD (a : ℝ) (u : ℤ → ℂ) (n : ℤ) (x : ℝ) : ℂ :=
  (a * (n : ℝ) * Real.exp ((n : ℝ) * x)) • u (n - 1)

/-- The full physical derivative, with constant Laurent term restored. -/
def stripPprime (a : ℝ) (g : ℤ → ℂ) : ℤ → ℝ → ℂ :=
  stripLaurentD a (fun n => (if n = 0 then 1 else 0) + g n)

private theorem stripBracket_sq' (n : ℤ) : stripBracket n ^ 2 = 1 + (n : ℝ) ^ 2 := by
  rw [stripBracket, Real.sq_sqrt (by positivity), stripFreq_eq, sq_abs]

private theorem stripBracket_shift' (n : ℤ) :
    stripBracket n ≤ 2 * stripBracket (n - 1) := by
  have h : stripBracket n ^ 2 ≤ (2 * stripBracket (n - 1)) ^ 2 := by
    rw [mul_pow, stripBracket_sq', stripBracket_sq']
    push_cast
    nlinarith [sq_nonneg ((n : ℝ) - 1), sq_nonneg ((n : ℝ) - 2)]
  nlinarith [stripBracket_pos' n, stripBracket_pos' (n - 1)]

private theorem stripFreq_le_bracket' (n : ℤ) : |(n : ℝ)| ≤ stripBracket n := by
  nlinarith [stripBracket_sq' n, sq_abs (n : ℝ), stripBracket_pos' n, abs_nonneg (n : ℝ)]

/-- Uniform bound at the exact limiting strip depth, separately for both signs. -/
theorem strip_laurent_exponential {T x : ℝ} (hx : x ∈ Icc 0 T) (n : ℤ) :
    stripWeight T (stripFreq n) x * Real.exp ((n : ℝ) * x) ≤
      Real.exp T * Real.sqrt (1 + Real.exp (((n - 1 : ℤ) : ℝ) * T) ^ 2) := by
  have hT : 0 ≤ T := hx.1.trans hx.2
  let v := Real.exp (((n - 1 : ℤ) : ℝ) * T)
  have hroot : 1 ≤ Real.sqrt (1 + v ^ 2) := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + v ^ 2 by nlinarith)
  have hv : v ≤ Real.sqrt (1 + v ^ 2) :=
    (Real.sqrt_sq (show 0 ≤ v from (Real.exp_pos _).le)).symm.le.trans
      (Real.sqrt_le_sqrt (by linarith))
  rw [stripWeight, ← Real.exp_add, stripFreq_eq]
  rcases le_total 0 (n : ℝ) with hn | hn
  · apply le_trans _ (mul_le_mul_of_nonneg_left hv (Real.exp_pos T).le)
    unfold v
    rw [← Real.exp_add, Real.exp_le_exp, abs_of_nonneg hn]
    push_cast
    have h := mul_le_mul_of_nonneg_left (show stripDepth T x ≤ T - x from min_le_right _ _) hn
    linarith
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hroot (Real.exp_pos T).le)
    rw [mul_one, Real.exp_le_exp, abs_of_nonpos hn]
    have h := mul_le_mul_of_nonneg_left (show stripDepth T x ≤ x from min_le_left _ _)
      (neg_nonneg.mpr hn)
    linarith

theorem stripLaurentD_bound {T : ℝ} (hT : 0 < T) {s : ℕ} (a : ℝ) {u : ℤ → ℂ}
    (hu : shapeData T (s + 1) u) :
    stripB T s (stripLaurentD a u) ∧
    stripBNorm T s (stripLaurentD a u) ≤
      (|a| * 2 ^ (s + 1) * Real.exp T) * shapeSize T (s + 1) u := by
  have hc (n : ℤ) : ContinuousOn (stripLaurentD a u n) (Icc 0 T) := by
    unfold stripLaurentD
    fun_prop
  let c := |a| * 2 ^ (s + 1) * Real.exp T
  let v := fun n => shapeWeight T (s + 1) n * ‖u n‖
  have hcol (n : ℤ) : stripColumn T s (stripLaurentD a u) n ≤ c * v (n - 1) := by
    let e := Real.sqrt (1 + Real.exp (((n - 1 : ℤ) : ℝ) * T) ^ 2)
    have hmode : stripModeSup T (stripFreq n) (stripLaurentD a u n) ≤
        |a| * stripBracket n * (Real.exp T * e) * ‖u (n - 1)‖ := by
      apply stripModeSup_le hT
      intro x hx
      rw [stripLaurentD, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (Real.exp_pos _)]
      calc
        _ = |a| * |(n : ℝ)| *
            (stripWeight T (stripFreq n) x * Real.exp ((n : ℝ) * x)) * ‖u (n - 1)‖ := by ring
        _ ≤ _ := by
          have he := strip_laurent_exponential hx n
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left (stripFreq_le_bracket' n) (abs_nonneg a)) he
              (mul_nonneg (stripWeight_pos ..).le (Real.exp_pos _).le)
              (mul_nonneg (abs_nonneg a) (stripBracket_nonneg n))) (norm_nonneg _)
    refine (mul_le_mul_of_nonneg_left hmode (pow_nonneg (stripBracket_nonneg n) s)).trans ?_
    have hpow := pow_le_pow_left₀ (stripBracket_nonneg n) (stripBracket_shift' n) (s + 1)
    calc
      _ = (|a| * Real.exp T * e * ‖u (n - 1)‖) * stripBracket n ^ (s + 1) := by ring
      _ ≤ (|a| * Real.exp T * e * ‖u (n - 1)‖) * (2 * stripBracket (n - 1)) ^ (s + 1) :=
        mul_le_mul_of_nonneg_left hpow (by unfold e; positivity)
      _ = _ := by
        unfold c v shapeWeight e
        rw [mul_pow]
        ring
  have hs : Summable (fun n : ℤ => v (n-1) ^ 2) :=
    (Equiv.subRight (1 : ℤ)).summable_iff.mpr hu
  have h := strip_l2_bound (u := fun n : ℤ => v (n - 1))
    (v := stripColumn T s (stripLaurentD a u)) (C := c) (by unfold c; positivity)
    hs (fun n => ⟨stripColumn_nonneg hT s hc n, hcol n⟩)
  refine ⟨⟨hc, h.1⟩, h.2.trans_eq ?_⟩
  have he : (∑' n : ℤ, v (n - 1) ^ 2) = ∑' n, v n ^ 2 :=
    (Equiv.subRight (1 : ℤ)).tsum_eq (fun n => v n ^ 2)
  rw [he]
  rfl

theorem shapeData_add_unit {T : ℝ} {s : ℕ} {g : ℤ → ℂ} (hg : shapeData T s g) :
    shapeData T s (fun n => (if n = 0 then 1 else 0) + g n) ∧
    shapeSize T s (fun n => (if n = 0 then 1 else 0) + g n) ≤
      Real.sqrt (4 + 2 * shapeSize T s g ^ 2) := by
  let v (n : ℤ) := (shapeWeight T s n * ‖g n‖) ^ 2
  let w (n : ℤ) := (shapeWeight T s n * ‖(if n = 0 then (1 : ℂ) else 0) + g n‖) ^ 2
  let z (n : ℤ) : ℝ := if n = 0 then 4 else 0
  have hz : HasSum z 4 := hasSum_ite_eq (0 : ℤ) (4 : ℝ)
  have hv : Summable v := hg
  have hbound (n : ℤ) : w n ≤ z n + 2 * v n := by
    by_cases h : n = 0
    · subst n
      have hw : shapeWeight T s 0 ^ 2 = 2 := by
        simp [shapeWeight, stripBracket, stripFreq]
        norm_num
      simp only [w, v, z, if_true, mul_pow, hw]
      have hnorm := norm_add_le (1 : ℂ) (g 0)
      rw [norm_one] at hnorm
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hnorm 2, sq_nonneg (‖g 0‖ - 1)]
    · simp only [w, v, z, if_neg h, zero_add]
      nlinarith [sq_nonneg (shapeWeight T s n * ‖g n‖)]
  have hsum := hz.summable.add (hv.mul_left 2)
  have hw : Summable w := Summable.of_nonneg_of_le (fun n => sq_nonneg _) hbound hsum
  refine ⟨hw, Real.sqrt_le_sqrt ?_⟩
  refine (hw.tsum_le_tsum hbound hsum).trans_eq ?_
  rw [hz.summable.tsum_add (hv.mul_left 2), hz.tsum_eq, hv.tsum_mul_left]
  unfold shapeSize
  rw [Real.sq_sqrt (tsum_nonneg fun n => sq_nonneg _)]

/-- Restoring the unperturbed circle gives the complete derivative estimate. -/
theorem stripPprime_bound {T : ℝ} (hT : 0 < T) {s : ℕ} (a : ℝ) {g : ℤ → ℂ}
    (hg : shapeData T (s + 1) g) :
    stripB T s (stripPprime a g) ∧
    stripBNorm T s (stripPprime a g) ≤
      (|a| * 2 ^ (s + 1) * Real.exp T) * Real.sqrt (4 + 2 * shapeSize T (s + 1) g ^ 2) := by
  obtain ⟨hm, hb⟩ := shapeData_add_unit hg
  obtain ⟨h₁, h₂⟩ := stripLaurentD_bound hT a hm
  exact ⟨h₁, h₂.trans (mul_le_mul_of_nonneg_left hb (by positivity))⟩

/-- The signed Fourier convolution at a fixed radial coordinate. -/
def stripProduct (f g : ℤ → ℝ → ℂ) (n : ℤ) (x : ℝ) : ℂ :=
  ∑' k, f k x * g (n - k) x

theorem stripWeight_freq_ge_one {T x : ℝ} (hx : x ∈ Icc 0 T) (n : ℤ) :
    1 ≤ stripWeight T (stripFreq n) x := by
  rw [stripWeight, Real.one_le_exp_iff, stripFreq_eq]
  exact mul_nonneg (abs_nonneg _) (stripDepth_nonneg hx)

theorem stripWeight_submultiplicative {T x : ℝ} (hx : x ∈ Icc 0 T) (n k : ℤ) :
    stripWeight T (stripFreq n) x ≤
      stripWeight T (stripFreq k) x * stripWeight T (stripFreq (n - k)) x := by
  unfold stripWeight
  rw [← Real.exp_add, Real.exp_le_exp, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (stripDepth_nonneg hx)
  simp only [stripFreq_eq, Int.cast_sub]
  exact (show |(n : ℝ)| = |(k : ℝ) + ((n : ℝ) - k)| by rw [add_sub_cancel]).le.trans
    (abs_add_le ..)

def stripAbs (T : ℝ) (f : ℤ → ℝ → ℂ) (n : ℤ) : ℝ :=
  stripModeSup T (stripFreq n) (f n)

theorem stripAbs_summable {T : ℝ} {s : ℕ} (hT : 0 < T) (hs : 1 ≤ s)
    {f : ℤ → ℝ → ℂ} (hf : stripB T s f) : Summable (stripAbs T f) :=
  strip_summable_of_weighted hs (fun n => stripModeSup_nonneg hT _ (hf.1 n)) hf.2

theorem stripAbs_point {T x : ℝ} {s : ℕ} {f : ℤ → ℝ → ℂ}
    (hf : stripB T s f) (hx : x ∈ Icc 0 T) (n : ℤ) : ‖f n x‖ ≤ stripAbs T f n :=
  (le_mul_of_one_le_left (norm_nonneg _) (stripWeight_freq_ge_one hx n)).trans
    (le_stripModeSup _ (hf.1 n) hx)

theorem stripProduct_point {T x : ℝ} {s : ℕ} {f g : ℤ → ℝ → ℂ}
    (hf : stripB T s f) (hg : stripB T s g) (hx : x ∈ Icc 0 T) (n k : ℤ) :
    stripWeight T (stripFreq n) x * ‖f k x * g (n - k) x‖ ≤
      stripAbs T f k * stripAbs T g (n - k) := by
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_right (stripWeight_submultiplicative hx n k)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans ?_
  rw [mul_mul_mul_comm]
  exact mul_le_mul (le_stripModeSup _ (hf.1 k) hx) (le_stripModeSup _ (hg.1 (n-k)) hx)
    (mul_nonneg (stripWeight_pos ..).le (norm_nonneg _))
    ((norm_nonneg _).trans (stripAbs_point hf hx k))

theorem stripProduct_bound (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 0 < T → ∀ {f g : ℤ → ℝ → ℂ},
      stripB T s f → stripB T s g →
      stripB T s (stripProduct f g) ∧
      stripBNorm T s (stripProduct f g) ≤ C * stripBNorm T s f * stripBNorm T s g := by
  obtain ⟨C, hC, hy⟩ := strip_weighted_young s hs
  refine ⟨C, hC, ?_⟩
  intro T hT f g hf hg
  let a := stripAbs T f
  let b := stripAbs T g
  have ha (n : ℤ) : 0 ≤ a n := stripModeSup_nonneg hT _ (hf.1 n)
  have hb (n : ℤ) : 0 ≤ b n := stripModeSup_nonneg hT _ (hg.1 n)
  have hsum := strip_summable_convolution ha hb
    (stripAbs_summable hT hs hf) (stripAbs_summable hT hs hg)
  have hp (n k : ℤ) (x : ℝ) (hx : x ∈ Icc 0 T) :
      ‖f k x * g (n - k) x‖ ≤ a k * b (n - k) :=
    (le_mul_of_one_le_left (norm_nonneg _) (stripWeight_freq_ge_one hx n)).trans
      (stripProduct_point hf hg hx n k)
  have hcont (n : ℤ) : ContinuousOn (stripProduct f g n) (Icc 0 T) :=
    continuousOn_tsum (f := fun k x => f k x * g (n - k) x)
      (fun k => (hf.1 k).mul (hg.1 (n - k))) (hsum n) (hp n)
  have hsup (n : ℤ) : stripAbs T (stripProduct f g) n ≤ ∑' k, a k * b (n - k) := by
    apply stripModeSup_le hT
    intro x hx
    have hnorm : Summable (fun k => ‖f k x * g (n - k) x‖) :=
      Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => hp n k x hx) (hsum n)
    refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hnorm)
      (stripWeight_pos T (stripFreq n) x).le).trans ?_
    rw [← hnorm.tsum_mul_left]
    exact (hnorm.mul_left _).tsum_le_tsum (stripProduct_point hf hg hx n) (hsum n)
  obtain ⟨hmem, hle⟩ := hy a b ha hb hf.2 hg.2
  have h := strip_l2_bound (C := 1) zero_le_one hmem (v := stripColumn T s (stripProduct f g))
    (fun n => ⟨stripColumn_nonneg hT s hcont n, by
      rw [one_mul]
      exact mul_le_mul_of_nonneg_left (hsup n) (pow_nonneg (stripBracket_nonneg n) _)⟩)
  rw [one_mul] at h
  exact ⟨⟨hcont, h.1⟩, h.2.trans hle⟩

namespace StripPacked

variable {T : ℝ} {s : ℕ}

def factor (s : ℕ) (hs : 1 ≤ s) : ℝ := (stripProduct_bound s hs).choose

theorem factor_pos (s : ℕ) (hs : 1 ≤ s) : 0 < factor s hs :=
  (stripProduct_bound s hs).choose_spec.1

def product (hT : 0 < T) (hs : 1 ≤ s) (U V : StripPacked T) : StripPacked T :=
  pack hT ((stripProduct_bound s hs).choose_spec.2 hT
    (raw_mem hT s U) (raw_mem hT s V)).1

theorem product_norm (hT : 0 < T) (hs : 1 ≤ s) (U V : StripPacked T) :
    ‖product hT hs U V‖ ≤ factor s hs * ‖U‖ * ‖V‖ := by
  unfold product
  rw [pack_norm]
  simpa only [raw_norm hT, factor] using
    ((stripProduct_bound s hs).choose_spec.2 hT (raw_mem hT s U) (raw_mem hT s V)).2

theorem raw_product (hT : 0 < T) (hs : 1 ≤ s) (U V : StripPacked T)
    (n : ℤ) {x : ℝ} (hx : x ∈ Icc 0 T) :
    raw s (product hT hs U V) n x = ∑' k, raw s U k x * raw s V (n - k) x :=
  raw_pack hT _ n hx

theorem summable_raw (hT : 0 < T) (hs : 1 ≤ s) (U : StripPacked T)
    {x : ℝ} (hx : x ∈ Icc 0 T) :
    Summable (fun n => ‖raw s U n x‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (stripAbs_point (raw_mem hT s U) hx)
    (stripAbs_summable hT hs (raw_mem hT s U))

theorem summable_product (hT : 0 < T) (hs : 1 ≤ s) (U V : StripPacked T)
    (n : ℤ) {x : ℝ} (hx : x ∈ Icc 0 T) :
    Summable (fun k => raw s U k x * raw s V (n - k) x) := by
  apply Summable.of_norm
  simp only [norm_mul]
  exact strip_summable_convolution (a := fun k => ‖raw s U k x‖)
    (b := fun k => ‖raw s V k x‖) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (summable_raw hT hs U hx) (summable_raw hT hs V hx) n

theorem product_comm (hT : 0 < T) (hs : 1 ≤ s) (U V : StripPacked T) :
    product hT hs U V = product hT hs V U := by
  apply raw_ext s
  intro n x hx
  rw [raw_product hT hs _ _ _ hx, raw_product hT hs _ _ _ hx]
  rw [← (Equiv.subLeft n).tsum_eq (fun k => raw s V k x * raw s U (n-k) x)]
  apply tsum_congr
  intro k
  change _ = raw s V (n-k) x * raw s U (n-(n-k)) x
  rw [sub_sub_cancel, mul_comm]

theorem product_add_left (hT : 0 < T) (hs : 1 ≤ s) (U V W : StripPacked T) :
    product hT hs (U + V) W = product hT hs U W + product hT hs V W := by
  apply raw_ext s
  intro n x hx
  rw [raw_product hT hs _ _ _ hx, raw_add,
    raw_product hT hs _ _ _ hx, raw_product hT hs _ _ _ hx]
  simp only [raw_add, add_mul]
  exact (summable_product hT hs U W n hx).tsum_add (summable_product hT hs V W n hx)

theorem product_smul_left (hT : 0 < T) (hs : 1 ≤ s) (c : ℂ) (U V : StripPacked T) :
    product hT hs (c • U) V = c • product hT hs U V := by
  apply raw_ext s
  intro n x hx
  rw [raw_product hT hs _ _ _ hx, raw_smul, raw_product hT hs _ _ _ hx]
  simp only [raw_smul, mul_assoc, tsum_mul_left]

theorem product_add_right (hT : 0 < T) (hs : 1 ≤ s) (U V W : StripPacked T) :
    product hT hs U (V + W) = product hT hs U V + product hT hs U W := by
  rw [product_comm _ _ U, product_add_left, product_comm _ _ V, product_comm _ _ W]

theorem product_smul_right (hT : 0 < T) (hs : 1 ≤ s) (c : ℂ) (U V : StripPacked T) :
    product hT hs U (c • V) = c • product hT hs U V := by
  rw [product_comm _ _ U, product_smul_left, product_comm _ _ V]

/-- Continuous complex-bilinear product in the unscaled norm of the strip. -/
def productCLM (hT : 0 < T) (hs : 1 ≤ s) :
    StripPacked T →L[ℂ] StripPacked T →L[ℂ] StripPacked T :=
  (LinearMap.mk₂ ℂ (product hT hs) (product_add_left hT hs) (product_smul_left hT hs)
    (product_add_right hT hs) (product_smul_right hT hs)).mkContinuous₂
      (factor s hs) (product_norm hT hs)

set_option maxHeartbeats 600000 in
/-- Absolute summability of the three-factor series licenses both changes of
index in the associativity proof. -/
private theorem product_assoc_aux (u v w : ℤ → ℂ)
    (hu : Summable fun k => ‖u k‖) (hv : Summable fun k => ‖v k‖)
    (hw : Summable fun k => ‖w k‖) (n : ℤ) :
    (∑' k, (∑' j, u j * v (k-j)) * w (n-k)) =
      ∑' j, u j * (∑' k, v k * w (n-j-k)) := by
  have hi : Function.Injective (fun p : ℤ × ℤ => (p.1, p.2 - p.1)) := by
    rintro ⟨j,k⟩ ⟨l,m⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, he⟩ := h
    exact Prod.ext rfl (sub_left_injective he)
  have huv : Summable (fun p : ℤ × ℤ => ‖u p.1 * v (p.2 - p.1)‖) :=
    by
      have hz : Summable (fun p : ℤ × ℤ => ‖u p.1 * v p.2‖) :=
        Summable.mul_norm (f := u) (g := v) hu hv
      have hz' := hz.comp_injective hi
      exact hz'
  have hall : Summable (Function.uncurry (fun j k : ℤ => u j * v (k-j) * w (n-k))) := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
      (huv.mul_right (∑' l, ‖w l‖))
    intro p
    change ‖u p.1 * v (p.2 - p.1) * w (n - p.2)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hw.le_tsum (n-p.2) (fun i _ => norm_nonneg _))
      (norm_nonneg _)
  calc
    _ = ∑' k, ∑' j, u j * v (k-j) * w (n-k) := by simp_rw [tsum_mul_right]
    _ = ∑' j, ∑' k, u j * v (k-j) * w (n-k) := hall.tsum_comm
    _ = _ := by
      apply tsum_congr
      intro j
      rw [← (Equiv.addRight j).tsum_eq (fun k => u j * v (k-j) * w (n-k)), ← tsum_mul_left]
      apply tsum_congr
      intro k
      change u j * v (k+j-j) * w (n-(k+j)) = _
      rw [add_sub_cancel_right, show n-(k+j) = n-j-k by ring, mul_assoc]

theorem product_assoc (hT : 0 < T) (hs : 1 ≤ s) (U V W : StripPacked T) :
    product hT hs (product hT hs U V) W = product hT hs U (product hT hs V W) := by
  apply raw_ext s
  intro n x hx
  simp only [raw_product hT hs _ _ _ hx]
  exact product_assoc_aux (fun k => raw s U k x) (fun k => raw s V k x)
    (fun k => raw s W k x) (summable_raw hT hs U hx) (summable_raw hT hs V hx)
    (summable_raw hT hs W hx) n

def unitMode (T : ℝ) : StripPacked T :=
  lp.single (E := fun _ : ℤ => C(Icc (0 : ℝ) T, ℂ)) 2 0 1

theorem raw_unitMode (s : ℕ) (n : ℤ) {x : ℝ} (hx : x ∈ Icc 0 T) :
    raw s (unitMode T) n x = if n = 0 then 1 else 0 := by
  rw [raw_at s _ _ hx]
  by_cases hn : n = 0
  · subst n
    simp [unitMode, weight, stripWeight, stripFreq, stripBracket]
  · simp [unitMode, hn]

theorem product_unit (hT : 0 < T) (hs : 1 ≤ s) (U : StripPacked T) :
    product hT hs (unitMode T) U = U := by
  apply raw_ext s
  intro n x hx
  rw [raw_product hT hs _ _ _ hx]
  rw [tsum_eq_single 0]
  · simp [raw_unitMode _ _ hx]
  · intro k hk
    simp [raw_unitMode _ _ hx, hk]

end StripPacked

/-- A unital Banach algebra using the equivalent norm `factor s hs * stripBNorm`.
The factor is independent of the width of the strip. Its only purpose is to
make the norm submultiplicative with constant one. -/
def StripAlgebra {T : ℝ} {s : ℕ} (_hT : 0 < T) (_hs : 1 ≤ s) := StripPacked T

namespace StripAlgebra

open StripPacked

variable {T : ℝ} {s : ℕ} {hT : 0 < T} {hs : 1 ≤ s}

instance : NormedAddCommGroup (StripAlgebra hT hs) :=
  inferInstanceAs (NormedAddCommGroup (StripPacked T))

instance : CompleteSpace (StripAlgebra hT hs) :=
  inferInstanceAs (CompleteSpace (StripPacked T))

instance : NormedSpace ℂ (StripAlgebra hT hs) :=
  inferInstanceAs (NormedSpace ℂ (StripPacked T))

private def scale (s : ℕ) (hs : 1 ≤ s) : ℂ := factor s hs

private theorem scale_ne (s : ℕ) (hs : 1 ≤ s) : scale s hs ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (factor_pos s hs).ne'

private theorem scale_norm (s : ℕ) (hs : 1 ≤ s) : ‖scale s hs‖ = factor s hs :=
  Complex.norm_real (factor s hs) |>.trans (Real.norm_of_nonneg (factor_pos s hs).le)

private def times (hT : 0 < T) (hs : 1 ≤ s) (U V : StripPacked T) : StripPacked T :=
  (scale s hs)⁻¹ • product hT hs U V

private def identity (T : ℝ) (hs : 1 ≤ s) : StripPacked T :=
  scale s hs • unitMode T

private theorem times_comm (hT : 0 < T) (hs : 1 ≤ s) (U V : StripPacked T) :
    times hT hs U V = times hT hs V U := by
  unfold times
  rw [product_comm]

private theorem times_one (hT : 0 < T) (hs : 1 ≤ s) (U : StripPacked T) :
    times hT hs (identity T hs) U = U := by
  unfold times identity
  rw [product_smul_left, product_unit, inv_smul_smul₀ (scale_ne s hs)]

private theorem times_zero (hT : 0 < T) (hs : 1 ≤ s) (U : StripPacked T) :
    times hT hs 0 U = 0 := by
  change (scale s hs)⁻¹ • productCLM hT hs 0 U = _
  simp

private theorem times_assoc (hT : 0 < T) (hs : 1 ≤ s) (U V W : StripPacked T) :
    times hT hs (times hT hs U V) W = times hT hs U (times hT hs V W) := by
  unfold times
  rw [product_smul_left, product_smul_right, product_assoc]

private theorem times_add (hT : 0 < T) (hs : 1 ≤ s) (U V W : StripPacked T) :
    times hT hs U (V+W) = times hT hs U V + times hT hs U W := by
  unfold times
  rw [product_add_right, smul_add]

private theorem times_add_left (hT : 0 < T) (hs : 1 ≤ s) (U V W : StripPacked T) :
    times hT hs (U+V) W = times hT hs U W + times hT hs V W := by
  unfold times
  rw [product_add_left, smul_add]

private theorem times_smul_left (hT : 0 < T) (hs : 1 ≤ s) (c : ℂ) (U V : StripPacked T) :
    times hT hs (c • U) V = c • times hT hs U V := by
  unfold times
  rw [product_smul_left, smul_comm]

private theorem times_smul_right (hT : 0 < T) (hs : 1 ≤ s) (c : ℂ) (U V : StripPacked T) :
    times hT hs U (c • V) = c • times hT hs U V := by
  unfold times
  rw [product_smul_right, smul_comm]

private theorem times_unpack (hT : 0 < T) (hs : 1 ≤ s) (U V : StripPacked T) :
    (scale s hs)⁻¹ • times hT hs U V =
    product hT hs ((scale s hs)⁻¹ • U) ((scale s hs)⁻¹ • V) := by
  unfold times
  rw [product_smul_left, product_smul_right]

instance : CommRing (StripAlgebra hT hs) where
  mul := times hT hs
  one := identity T hs
  mul_assoc := times_assoc hT hs
  one_mul := times_one hT hs
  mul_one x := (times_comm hT hs x _).trans (times_one hT hs x)
  zero_mul := times_zero hT hs
  mul_zero x := (times_comm hT hs x _).trans (times_zero hT hs x)
  left_distrib := times_add hT hs
  right_distrib := times_add_left hT hs
  mul_comm := times_comm hT hs

instance : NormedCommRing (StripAlgebra hT hs) where
  dist_eq U V := by rw [dist_comm, dist_eq_norm, sub_eq_add_neg, add_comm]
  norm_mul_le U V := by
    change ‖(scale s hs)⁻¹ • product hT hs U V‖ ≤ ‖(U : StripPacked T)‖ * ‖(V : StripPacked T)‖
    rw [norm_smul, norm_inv, scale_norm, inv_mul_le_iff₀ (factor_pos s hs), ← mul_assoc]
    exact product_norm hT hs U V

instance : Algebra ℂ (StripAlgebra hT hs) :=
  Algebra.ofModule (times_smul_left hT hs) (times_smul_right hT hs)

instance : NormedAlgebra ℂ (StripAlgebra hT hs) where
  norm_smul_le := norm_smul_le

/-- Return to the original, unscaled coordinates before using the Green bounds. -/
def unpack (U : StripAlgebra hT hs) : StripPacked T := (scale s hs)⁻¹ • (U : StripPacked T)

def embed (hT : 0 < T) (hs : 1 ≤ s) (U : StripPacked T) : StripAlgebra hT hs :=
  scale s hs • U

theorem unpack_embed (hT : 0 < T) (hs : 1 ≤ s) (U : StripPacked T) :
    unpack (embed hT hs U) = U := inv_smul_smul₀ (scale_ne s hs) U

theorem embed_unpack (U : StripAlgebra hT hs) : embed hT hs (unpack U) = U :=
  smul_inv_smul₀ (scale_ne s hs) (U : StripPacked T)

theorem unpack_mul (U V : StripAlgebra hT hs) :
    unpack (U * V) = product hT hs (unpack U) (unpack V) :=
  times_unpack hT hs U V

theorem unpack_one :
    unpack (1 : StripAlgebra hT hs) = unitMode T :=
  inv_smul_smul₀ (scale_ne s hs) (unitMode T)

def coeff (U : StripAlgebra hT hs) := raw s (unpack U)

theorem coeff_mem (U : StripAlgebra hT hs) : stripB T s (coeff U) :=
  raw_mem hT s (unpack U)

theorem norm_eq (U : StripAlgebra hT hs) :
    ‖U‖ = factor s hs * stripBNorm T s (coeff U) := by
  rw [coeff, raw_norm hT]
  calc
    ‖U‖ = ‖scale s hs • unpack U‖ := congrArg norm (embed_unpack U).symm
    _ = _ := by rw [norm_smul, scale_norm]

theorem coeff_mul (U V : StripAlgebra hT hs) (n : ℤ) {x : ℝ} (hx : x ∈ Icc 0 T) :
    coeff (U * V) n x = ∑' k, coeff U k x * coeff V (n-k) x := by
  unfold coeff
  rw [unpack_mul, raw_product hT hs _ _ n hx]

end StripAlgebra

/-- The shape increment has no unperturbed contribution. -/
theorem stripPprime_sub (a : ℝ) (g : ℤ → ℂ) :
    stripPprime a g - stripPprime a 0 = stripLaurentD a g := by
  funext n x
  simp only [Pi.sub_apply, stripPprime, stripLaurentD, Pi.zero_apply, add_zero]
  rw [← smul_sub, add_sub_cancel_left]

theorem stripPprime_sub_bound {T : ℝ} (hT : 0 < T) {s : ℕ} (a : ℝ) {g : ℤ → ℂ}
    (hg : shapeData T (s + 1) g) :
    stripB T s (stripPprime a g - stripPprime a 0) ∧
    stripBNorm T s (stripPprime a g - stripPprime a 0) ≤
      (|a| * 2 ^ (s + 1) * Real.exp T) * shapeSize T (s + 1) g := by
  rw [stripPprime_sub]
  exact stripLaurentD_bound hT a hg

/-- Conjugating a Fourier series reflects the frequency. -/
def stripConjugate (f : ℤ → ℝ → ℂ) (n : ℤ) (x : ℝ) : ℂ := conj (f (-n) x)

theorem stripConjugate_isometry {T : ℝ} {s : ℕ} {f : ℤ → ℝ → ℂ}
    (hf : stripB T s f) :
    stripB T s (stripConjugate f) ∧ stripBNorm T s (stripConjugate f) = stripBNorm T s f := by
  have hc (n : ℤ) : ContinuousOn (stripConjugate f n) (Icc 0 T) :=
    Complex.continuous_conj.comp_continuousOn (hf.1 (-n))
  have he (n : ℤ) : stripColumn T s (stripConjugate f) n = stripColumn T s f (-n) := by
    simp [stripColumn, stripConjugate, stripBracket, stripFreq, stripModeSup]
  refine ⟨⟨hc, ?_⟩, ?_⟩
  · simp only [he]
    exact (Equiv.neg ℤ).summable_iff.mpr hf.2
  · simp only [stripBNorm, he]
    exact congrArg Real.sqrt ((Equiv.neg ℤ).tsum_eq (fun n => stripColumn T s f n ^ 2))

/-- The coefficient family of the conformal potential. -/
def stripPotential (a : ℝ) (g : ℤ → ℂ) : ℤ → ℝ → ℂ :=
  stripProduct (stripPprime a g) (stripConjugate (stripPprime a g))

theorem stripPotential_bound {T : ℝ} (hT : 0 < T) {s : ℕ} (hs : 1 ≤ s)
    (a : ℝ) {g : ℤ → ℂ} (hg : shapeData T (s + 1) g) :
    stripB T s (stripPotential a g) ∧ stripBNorm T s (stripPotential a g) ≤
      StripPacked.factor s hs * stripBNorm T s (stripPprime a g) ^ 2 := by
  have hp := (stripPprime_bound hT a hg).1
  obtain ⟨hc, he⟩ := stripConjugate_isometry hp
  obtain ⟨hm, hn⟩ := (stripProduct_bound s hs).choose_spec.2 hT hp hc
  refine ⟨hm, ?_⟩
  rw [he, mul_assoc, ← sq] at hn
  exact hn

end FPW
