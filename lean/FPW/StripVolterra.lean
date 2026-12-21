import FPW.StripInverse

/-!
# Low Fourier modes from the outer Cauchy data

A second-order Volterra integral starts at the outer end of the strip.
Conjugating only the low modes by exp(λ(x-T)) gives a small operator
without changing the high-frequency Green kernel at the radial base.
-/

noncomputable section
open Set Filter Topology MeasureTheory

namespace FPW
namespace StripPacked

variable {T : ℝ} {s : ℕ}

/-- The source part of the second-order initial-value formula at T. -/
def volterraMode (T : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y in x..T, (y - x) • f y

private theorem right_integral_continuous (hT : 0 < T) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 T)) :
    ContinuousOn (fun x => ∫ y in x..T, f y) (Icc 0 T) := by
  let g := f ∘ (fun x => max 0 (min T x))
  have hg : Continuous g :=
    hf.comp_continuous (by fun_prop)
      (fun x => ⟨le_max_left _ _, max_le hT.le (min_le_left _ _)⟩)
  have he : EqOn g f (Icc 0 T) := by
    intro x hx
    simp only [g, Function.comp_apply, min_eq_right hx.2, max_eq_right hx.1]
  have hd : ∀ x, HasDerivAt (fun u => ∫ y in u..T, g y) (-g x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_left (hg.intervalIntegrable x T)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  refine (continuous_iff_continuousAt.mpr
    (fun x => (hd x).continuousAt)).continuousOn.congr ?_
  intro x hx
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le hx.2] at hy
  exact (he ⟨hx.1.trans hy.1, hy.2⟩).symm

theorem volterraMode_continuous (hT : 0 < T) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 T)) : ContinuousOn (volterraMode T f) (Icc 0 T) := by
  have hy : ContinuousOn (fun y : ℝ => y • f y) (Icc 0 T) := continuousOn_id.smul hf
  have hc := (right_integral_continuous hT hy).sub
    (continuousOn_id.smul (right_integral_continuous hT hf))
  refine hc.congr ?_
  intro x hx
  have hs : Icc x T ⊆ Icc 0 T := Icc_subset_Icc hx.1 le_rfl
  have hxf : ContinuousOn (fun y => x • f y) (Icc x T) :=
    continuousOn_const.smul (hf.mono hs)
  change volterraMode T f x = (∫ y in x..T, y • f y) - x • (∫ y in x..T, f y)
  unfold volterraMode
  rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_sub
    ((hy.mono hs).intervalIntegrable_of_Icc hx.2) (hxf.intervalIntegrable_of_Icc hx.2)]
  simp only [sub_smul]

private theorem closed_strip_eq {T : ℝ} (hT : 0 < T) {u v : ℝ → ℂ}
    (hu : ContinuousOn u (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (h : EqOn u v (Ioo 0 T)) : EqOn u v (Icc 0 T) := by
  let p := fun x => max 0 (min T x)
  have hp : ∀ x, p x ∈ Icc 0 T := fun _ => ⟨le_max_left _ _, max_le hT.le (min_le_left _ _)⟩
  have hpc : Continuous p := by unfold p; fun_prop
  have he : ∀ x ∈ Icc 0 T, p x = x := fun x hx => by
    unfold p
    rw [min_eq_right hx.2, max_eq_right hx.1]
  have heq : EqOn (u ∘ p) (v ∘ p) (Ioo 0 T) := fun x hx => by
    simpa only [Function.comp_apply, he x (Ioo_subset_Icc_self hx)] using h hx
  have hc := heq.closure (hu.comp_continuous hpc hp) (hv.comp_continuous hpc hp)
  rw [closure_Ioo hT.ne] at hc
  exact fun x hx => by simpa only [Function.comp_apply, he x hx] using hc hx

/-- The sign in the terminal Cauchy formula follows by differentiating
(t-x)u′(t)-u(t). Only continuity from the left is used at T. -/
theorem volterraMode_terminal (hT : 0 < T) {u v f : ℝ → ℂ}
    (hu : ContinuousOn u (Icc 0 T)) (hv : ContinuousOn v (Ioc 0 T))
    (hf : ContinuousOn f (Icc 0 T))
    (hu' : ∀ t ∈ Ioo 0 T, HasDerivAt u (v t) t)
    (hv' : ∀ t ∈ Ioo 0 T, HasDerivAt v (f t) t) :
    EqOn u (fun x => u T + (x - T) • v T + volterraMode T f x) (Icc 0 T) := by
  apply closed_strip_eq hT hu
    ((continuousOn_const.add ((continuousOn_id.sub continuousOn_const).smul continuousOn_const)).add
      (volterraMode_continuous hT hf))
  intro x hx
  have hs : Icc x T ⊆ Icc 0 T := Icc_subset_Icc hx.1.le le_rfl
  have hs' : Icc x T ⊆ Ioc 0 T := fun _ hy => ⟨hx.1.trans_le hy.1, hy.2⟩
  have hi : ContinuousOn (fun t => (t - x) • f t) (Icc x T) :=
    (continuousOn_id.sub continuousOn_const).smul (hf.mono hs)
  have hc : ContinuousOn (fun t => (t - x) • v t - u t) (Icc x T) :=
    ((continuousOn_id.sub continuousOn_const).smul (hv.mono hs')).sub (hu.mono hs)
  have hd : ∀ t ∈ Ioo x T, HasDerivAt (fun r => (r - x) • v r - u r) ((t - x) • f t) t := by
    intro t ht
    have ht' : t ∈ Ioo 0 T := ⟨hx.1.trans ht.1, ht.2⟩
    have h := (((hasDerivAt_id' t).sub_const x).fun_smul (hv' t ht')).fun_sub (hu' t ht')
    simpa only [one_smul, add_sub_cancel_right] using h
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.2.le hc hd
    (hi.intervalIntegrable_of_Icc (μ := volume) hx.2.le)
  change u x = u T + (x - T) • v T + volterraMode T f x
  unfold volterraMode
  rw [he, sub_self, zero_smul, zero_sub, sub_neg_eq_add, ← add_assoc,
    ← neg_sub x T, neg_smul]
  abel

/-- Exponential multiplier restricted to the low block. -/
def tilt (T : ℝ) (K : ℕ) (r : ℝ) (n : ℤ) (x : ℝ) : ℝ :=
  if K < n.natAbs then 1 else Real.exp (r * (x - T))

theorem tilt_pos (T : ℝ) (K : ℕ) (r : ℝ) (n : ℤ) (x : ℝ) : 0 < tilt T K r n x := by
  unfold tilt
  split <;> positivity

theorem tilt_cancel (T : ℝ) (K : ℕ) (r : ℝ) (n : ℤ) (x : ℝ) :
    tilt T K r n x * tilt T K (-r) n x = 1 := by
  by_cases hn : K < n.natAbs
  · simp [tilt, hn]
  · simp only [tilt, if_neg hn, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]

theorem tilt_continuous (T : ℝ) (K : ℕ) (r : ℝ) (n : ℤ) :
    Continuous (tilt T K r n) := by
  unfold tilt
  by_cases hn : K < n.natAbs
  · simp only [if_pos hn]
    exact continuous_const
  · simp only [if_neg hn]
    fun_prop

theorem tilt_le {x : ℝ} (hx : x ∈ Icc 0 T) (K : ℕ) (r : ℝ) (n : ℤ) :
    tilt T K r n x ≤ Real.exp (|r| * T) := by
  unfold tilt
  split
  · exact Real.one_le_exp_iff.mpr (mul_nonneg (abs_nonneg _) (hx.1.trans hx.2))
  · rw [Real.exp_le_exp]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hx.2)]
    exact mul_le_mul_of_nonneg_left (by linarith [hx.1]) (abs_nonneg _)

def vKernel (r x y : ℝ) : ℝ := (y - x) * Real.exp (r * (x - y))

def vMode (T r : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y in x..T, vKernel r x y • f y

theorem vMode_factor (T r : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    vMode T r f x = Real.exp (r * (x - T)) •
      volterraMode T (fun y => Real.exp (-r * (y - T)) • f y) x := by
  unfold vMode volterraMode
  rw [← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro y _
  simp only [smul_smul, vKernel]
  rw [mul_left_comm (Real.exp _), ← Real.exp_add]
  ring_nf

theorem vMode_continuous (hT : 0 < T) (r : ℝ) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 T)) : ContinuousOn (vMode T r f) (Icc 0 T) := by
  have hc : Continuous (fun x => Real.exp (r * (x - T))) := by fun_prop
  have hd : Continuous (fun x => Real.exp (-r * (x - T))) := by fun_prop
  exact (hc.continuousOn.smul
    (volterraMode_continuous hT (hd.continuousOn.smul hf))).congr
      (fun x _ => vMode_factor T r f x)

theorem low_frequency {K : ℕ} {n : ℤ} (hn : n.natAbs ≤ K) :
    stripFreq n ≤ (K : ℝ) := Nat.cast_le.mpr hn

theorem low_bracket {K : ℕ} {n : ℤ} (hn : n.natAbs ≤ K) :
    stripBracket n ≤ (K : ℝ) + 1 := by
  have hp : 0 ≤ stripFreq n := Nat.cast_nonneg _
  exact Real.sqrt_le_iff.mpr ⟨by positivity,
    by nlinarith [pow_le_pow_left₀ hp (low_frequency hn) 2,
      (Nat.cast_nonneg K : 0 ≤ (K : ℝ))]⟩

/-- The low-mode kernel after conjugation, with the full triangular
analytic weight. The bound can be made small with K fixed. -/
theorem vKernel_bound {K : ℕ} {n : ℤ} (hn : n.natAbs ≤ K) {α : ℝ}
    (hα : 0 < α) {x y : ℝ} (hxy : x ≤ y) (T : ℝ) :
    stripWeight T (stripFreq n) x * vKernel (K + α) x y ≤
      stripWeight T (stripFreq n) y / α := by
  have hp := sub_nonneg.mpr hxy
  have hf : 0 ≤ stripFreq n := Nat.cast_nonneg _
  have hi : stripFreq n * (stripDepth T x - stripDepth T y) ≤ (K : ℝ) * (y - x) := by
    have h := stripDepth_le_sub T x y
    rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub] at h
    exact (mul_le_mul_of_nonneg_left h hf).trans
      (mul_le_mul_of_nonneg_right (low_frequency hn) hp)
  have he : stripWeight T (stripFreq n) x * Real.exp ((K + α) * (x - y)) *
      Real.exp (α * (y - x)) ≤ stripWeight T (stripFreq n) y := by
    unfold stripWeight
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith
  apply (le_div_iff₀ hα).mpr
  have hd : α * (y - x) ≤ Real.exp (α * (y - x)) := by
    linarith [Real.add_one_le_exp (α * (y - x))]
  unfold vKernel
  refine le_trans ?_ he
  rw [show stripWeight T (stripFreq n) x * ((y - x) * Real.exp ((K + α) * (x - y))) * α =
    stripWeight T (stripFreq n) x * Real.exp ((K + α) * (x - y)) * (α * (y - x)) by ring]
  exact mul_le_mul_of_nonneg_left hd (mul_nonneg (stripWeight_pos ..).le (Real.exp_pos _).le)

theorem vMode_bound (hT : 0 < T) {K : ℕ} {n : ℤ} (hn : n.natAbs ≤ K) {α : ℝ}
    (hα : 0 < α) {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 T))
    {x : ℝ} (hx : x ∈ Icc 0 T) :
    stripWeight T (stripFreq n) x * ‖vMode T (K + α) f x‖ ≤
      T / α * stripModeSup T (stripFreq n) f := by
  let m := stripFreq n
  let B := stripModeSup T m f
  have hw := stripWeight_pos T m x
  have hb : 0 ≤ B := stripModeSup_nonneg hT _ hf
  have hbound : ∀ y ∈ Set.uIoc x T, ‖vKernel (K + α) x y • f y‖ ≤ B / α / stripWeight T m x := by
    intro y hy
    rw [uIoc_of_le hx.2] at hy
    have hy' : y ∈ Icc 0 T := ⟨hx.1.trans hy.1.le, hy.2⟩
    have hpos : 0 ≤ vKernel (K + α) x y :=
      mul_nonneg (sub_nonneg.mpr hy.1.le) (Real.exp_pos _).le
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos, le_div_iff₀ hw, mul_comm _ (stripWeight ..),
      ← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (vKernel_bound hn hα hy.1.le T) (norm_nonneg _)).trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (le_stripModeSup m hf hy') hα.le
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [abs_of_nonneg (sub_nonneg.mpr hx.2)] at h
  refine (mul_le_mul_of_nonneg_left h hw.le).trans ?_
  rw [← mul_assoc, mul_div_cancel₀ _ hw.ne']
  exact (mul_le_mul_of_nonneg_left (sub_le_self T hx.1)
    (div_nonneg hb hα.le)).trans_eq (by unfold B m; ring)

def lowIntegral (T : ℝ) (K : ℕ) (α : ℝ) (f : ℤ → ℝ → ℂ) (n : ℤ) : ℝ → ℂ :=
  if K < n.natAbs then 0 else vMode T (K + α) (f n)

theorem lowIntegral_bound (hT : 0 < T) (K : ℕ) {α : ℝ} (hα : 0 < α)
    {f : ℤ → ℝ → ℂ} (hf : stripB T s f) :
    stripB T (s + 1) (lowIntegral T K α f) ∧
    stripBNorm T (s + 1) (lowIntegral T K α f) ≤
      ((K : ℝ) + 1) * (T / α) * stripBNorm T s f := by
  have hC : 0 ≤ ((K : ℝ) + 1) * (T / α) := by positivity
  have hc : ∀ n, ContinuousOn (lowIntegral T K α f n) (Icc 0 T) := by
    intro n
    unfold lowIntegral
    split
    · exact continuousOn_const
    · exact vMode_continuous hT _ (hf.1 n)
  apply stripB_bound hT hC hf hc
  intro n
  by_cases hn : K < n.natAbs
  · refine le_trans ?_ (mul_nonneg hC (stripColumn_nonneg hT s hf.1 n))
    rw [stripColumn, lowIntegral, if_pos hn]
    exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (stripBracket_nonneg n) _)
      (stripModeSup_le hT (by simp))
  · have hn' := le_of_not_gt hn
    have hm : stripModeSup T (stripFreq n) (lowIntegral T K α f n) ≤
        T / α * stripModeSup T (stripFreq n) (f n) := by
      rw [lowIntegral, if_neg hn]
      exact stripModeSup_le hT (fun _ hx => vMode_bound hT hn' hα (hf.1 n) hx)
    calc
      _ ≤ stripBracket n ^ (s + 1) * (T / α * stripModeSup T (stripFreq n) (f n)) :=
        mul_le_mul_of_nonneg_left hm (pow_nonneg (stripBracket_nonneg n) _)
      _ = stripBracket n * (T / α) * stripColumn T s f n := by
        unfold stripColumn
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (low_bracket hn') (by positivity))
        (stripColumn_nonneg hT s hf.1 n)

theorem lowIntegral_add {T : ℝ} (K : ℕ) (α : ℝ)
    {f g : ℤ → ℝ → ℂ} (hf : ∀ n, ContinuousOn (f n) (Icc 0 T))
    (hg : ∀ n, ContinuousOn (g n) (Icc 0 T)) (n : ℤ) {x : ℝ} (hx : x ∈ Icc 0 T) :
    lowIntegral T K α (fun j y => f j y + g j y) n x =
    lowIntegral T K α f n x + lowIntegral T K α g n x := by
  by_cases hn : K < n.natAbs
  · simp [lowIntegral, hn]
  · have hk : Continuous (vKernel (K + α) x) := by unfold vKernel; fun_prop
    have hi : Icc x T ⊆ Icc 0 T := Icc_subset_Icc hx.1 le_rfl
    simp only [lowIntegral, if_neg hn, vMode, smul_add]
    exact intervalIntegral.integral_add
      ((hk.continuousOn.smul ((hf n).mono hi)).intervalIntegrable_of_Icc hx.2)
      ((hk.continuousOn.smul ((hg n).mono hi)).intervalIntegrable_of_Icc hx.2)

theorem lowIntegral_smul (T : ℝ) (K : ℕ) (α : ℝ) (c : ℂ)
    (f : ℤ → ℝ → ℂ) (n : ℤ) (x : ℝ) :
    lowIntegral T K α (fun j y => c * f j y) n x = c * lowIntegral T K α f n x := by
  by_cases hn : K < n.natAbs
  · simp [lowIntegral, hn]
  · simp only [lowIntegral, if_neg hn, vMode]
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y _
    exact smul_comm _ c _

def volterra (hT : 0 < T) (s K : ℕ) {α : ℝ} (hα : 0 < α) :
    StripPacked T →L[ℂ] StripPacked T := by
  let H := fun U => lowIntegral_bound hT K hα (raw_mem hT s U)
  let L : StripPacked T →ₗ[ℂ] StripPacked T :=
    { toFun := fun U => pack hT (H U).1
      map_add' := by
        intro U V
        apply raw_ext (s + 1)
        intro n x hx
        rw [raw_pack _ _ _ hx, raw_add, raw_pack _ _ _ hx, raw_pack _ _ _ hx]
        have he : raw s (U + V) = fun j y => raw s U j y + raw s V j y :=
          funext (fun j => funext (raw_add s U V j))
        rw [he]
        exact lowIntegral_add K α (raw_continuous s U) (raw_continuous s V) n hx
      map_smul' := by
        intro c U
        apply raw_ext (s + 1)
        intro n x hx
        rw [RingHom.id_apply, raw_pack _ _ _ hx, raw_smul, raw_pack _ _ _ hx]
        have he : raw s (c • U) = fun j y => c * raw s U j y :=
          funext (fun j => funext (raw_smul s c U j))
        rw [he]
        exact lowIntegral_smul T K α c (raw s U) n x }
  refine L.mkContinuous (((K : ℝ) + 1) * (T / α)) (fun U => ?_)
  change ‖pack hT (H U).1‖ ≤ _
  rw [pack_norm]
  exact (H U).2.trans_eq (by rw [raw_norm hT])

theorem raw_volterra (hT : 0 < T) (s K : ℕ) {α : ℝ} (hα : 0 < α)
    (U : StripPacked T) (n : ℤ) {x : ℝ} (hx : x ∈ Icc 0 T) :
    raw (s + 1) (volterra hT s K hα U) n x = lowIntegral T K α (raw s U) n x :=
  raw_pack hT (lowIntegral_bound hT K hα (raw_mem hT s U)).1 n hx

theorem volterra_norm (hT : 0 < T) (s K : ℕ) {α : ℝ} (hα : 0 < α) :
    ‖volterra hT s K hα‖ ≤ ((K : ℝ) + 1) * (T / α) := by
  refine (volterra hT s K hα).opNorm_le_bound (by positivity) (fun U => ?_)
  have h := lowIntegral_bound hT K hα (raw_mem hT s U)
  change ‖pack hT h.1‖ ≤ _
  rw [pack_norm]
  exact h.2.trans_eq (by rw [raw_norm hT])

/-! ### Bounded real-axis multipliers on the packed coordinates -/

def byProfile (φ : ℤ → ℝ → ℝ) (f : ℤ → ℝ → ℂ) (n : ℤ) (x : ℝ) : ℂ :=
  φ n x • f n x

theorem profile_bound (hT : 0 < T) {φ : ℤ → ℝ → ℝ} {M : ℝ}
    (hc : ∀ n, Continuous (φ n)) (hb : ∀ n, ∀ x ∈ Icc 0 T, |φ n x| ≤ M)
    {f : ℤ → ℝ → ℂ} (hf : stripB T s f) :
    stripB T s (byProfile φ f) ∧ stripBNorm T s (byProfile φ f) ≤ M * stripBNorm T s f := by
  have hM := (abs_nonneg _).trans (hb 0 0 (left_mem_Icc.mpr hT.le))
  apply stripB_bound hT hM hf (fun n => (hc n).continuousOn.smul (hf.1 n))
  intro n
  unfold stripColumn
  rw [mul_left_comm M]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (stripBracket_nonneg n) s)
  apply stripModeSup_le hT
  intro x hx
  change stripWeight T (stripFreq n) x * ‖φ n x • f n x‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, mul_left_comm]
  exact mul_le_mul (hb n x hx) (le_stripModeSup _ (hf.1 n) hx)
    (mul_nonneg (stripWeight_pos _ _ _).le (norm_nonneg _)) hM

def profileOp (hT : 0 < T) (q : ℕ) (φ : ℤ → ℝ → ℝ) (M : ℝ)
    (hc : ∀ n, Continuous (φ n)) (hb : ∀ n, ∀ x ∈ Icc 0 T, |φ n x| ≤ M) :
    StripPacked T →L[ℂ] StripPacked T := by
  let H := fun U => profile_bound hT hc hb (raw_mem hT q U)
  let L : StripPacked T →ₗ[ℂ] StripPacked T :=
    { toFun := fun U => pack hT (H U).1
      map_add' := by
        intro U V
        apply raw_ext q
        intro n x hx
        rw [raw_pack _ _ _ hx, raw_add, raw_pack _ _ _ hx, raw_pack _ _ _ hx]
        simp only [byProfile, raw_add, smul_add]
      map_smul' := by
        intro c U
        apply raw_ext q
        intro n x hx
        rw [RingHom.id_apply, raw_pack _ _ _ hx, raw_smul, raw_pack _ _ _ hx]
        simp only [byProfile, raw_smul]
        exact smul_comm _ c _ }
  refine L.mkContinuous M (fun U => ?_)
  change ‖pack hT (H U).1‖ ≤ _
  rw [pack_norm]
  exact (H U).2.trans_eq (by rw [raw_norm hT])

theorem raw_profileOp (hT : 0 < T) (q : ℕ) (φ : ℤ → ℝ → ℝ) (M : ℝ)
    (hc : ∀ n, Continuous (φ n)) (hb : ∀ n, ∀ x ∈ Icc 0 T, |φ n x| ≤ M)
    (U : StripPacked T) (n : ℤ) {x : ℝ} (hx : x ∈ Icc 0 T) :
    raw q (profileOp hT q φ M hc hb U) n x = φ n x • raw q U n x :=
  raw_pack hT (profile_bound hT hc hb (raw_mem hT q U)).1 n hx

theorem profileOp_norm (hT : 0 < T) (q : ℕ) (φ : ℤ → ℝ → ℝ) (M : ℝ)
    (hc : ∀ n, Continuous (φ n)) (hb : ∀ n, ∀ x ∈ Icc 0 T, |φ n x| ≤ M) :
    ‖profileOp hT q φ M hc hb‖ ≤ M := by
  have hM := (abs_nonneg _).trans (hb 0 0 (left_mem_Icc.mpr hT.le))
  refine (profileOp hT q φ M hc hb).opNorm_le_bound hM (fun U => ?_)
  have h := profile_bound hT hc hb (raw_mem hT q U)
  change ‖pack hT h.1‖ ≤ _
  rw [pack_norm]
  exact h.2.trans_eq (by rw [raw_norm hT])

def tiltOp (hT : 0 < T) (q K : ℕ) (r : ℝ) : StripPacked T →L[ℝ] StripPacked T :=
  (profileOp hT q (tilt T K r) (Real.exp (|r| * T)) (tilt_continuous T K r)
    (fun n _ hx => (abs_of_pos (tilt_pos ..)).le.trans (tilt_le hx K r n))).restrictScalars ℝ

theorem raw_tiltOp (hT : 0 < T) (q K : ℕ) (r : ℝ) (U : StripPacked T)
    (n : ℤ) {x : ℝ} (hx : x ∈ Icc 0 T) :
    raw q (tiltOp hT q K r U) n x = tilt T K r n x • raw q U n x :=
  raw_profileOp hT q (tilt T K r) (Real.exp (|r| * T)) (tilt_continuous T K r)
    (fun n _ hy => (abs_of_pos (tilt_pos ..)).le.trans (tilt_le hy K r n)) U n hx

theorem tiltOp_cancel (hT : 0 < T) (q K : ℕ) (r : ℝ) (U : StripPacked T) :
    tiltOp hT q K r (tiltOp hT q K (-r) U) = U := by
  apply raw_ext q
  intro n x hx
  rw [raw_tiltOp _ _ _ _ _ _ hx, raw_tiltOp _ _ _ _ _ _ hx, smul_smul, tilt_cancel, one_smul]

theorem tiltOp_reverse (hT : 0 < T) (q K : ℕ) (r : ℝ) (U : StripPacked T) :
    tiltOp hT q K (-r) (tiltOp hT q K r U) = U := by
  simpa only [neg_neg] using tiltOp_cancel hT q K (-r) U

def capSquare (K : ℕ) (n : ℤ) (_ : ℝ) : ℝ :=
  if K < n.natAbs then 0 else stripFreq n ^ 2

theorem capSquare_le (K : ℕ) (n : ℤ) (x : ℝ) : |capSquare K n x| ≤ (K : ℝ) ^ 2 := by
  by_cases hn : K < n.natAbs
  · rw [capSquare, if_pos hn, abs_zero]
    exact sq_nonneg _
  · rw [capSquare, if_neg hn, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (low_frequency (le_of_not_gt hn)) _

def squareOp (hT : 0 < T) (q K : ℕ) : StripPacked T →L[ℝ] StripPacked T :=
  (profileOp hT q (capSquare K) ((K : ℝ) ^ 2) (fun _ => continuous_const)
    (fun n x _ => capSquare_le K n x)).restrictScalars ℝ

theorem squareOp_norm (hT : 0 < T) (q K : ℕ) : ‖squareOp hT q K‖ ≤ (K : ℝ) ^ 2 :=
  profileOp_norm hT q (capSquare K) ((K : ℝ) ^ 2) (fun _ => continuous_const)
    (fun n x _ => capSquare_le K n x)

theorem raw_squareOp (hT : 0 < T) (q K : ℕ) (U : StripPacked T)
    (n : ℤ) {x : ℝ} (hx : x ∈ Icc 0 T) :
    raw q (squareOp hT q K U) n x = capSquare K n x • raw q U n x :=
  raw_profileOp hT q (capSquare K) ((K : ℝ) ^ 2) (fun _ => continuous_const)
    (fun j y _ => capSquare_le K j y) U n hx

/-- Low-frequency extension of a terminal value by a fixed radial profile. -/
def lowDatum (K : ℕ) (p : ℝ → ℝ) (z : ℤ → ℂ) (n : ℤ) (x : ℝ) : ℂ :=
  if K < n.natAbs then 0 else p x • z n

theorem lowDatum_bound (hT : 0 < T) (q K : ℕ) {p : ℝ → ℝ} {M : ℝ}
    (hp : Continuous p) (hb : ∀ x ∈ Icc 0 T, |p x| ≤ M) (z : StripEndpoint) :
    stripB T q (lowDatum K p (endpoint q z)) ∧
    stripBNorm T q (lowDatum K p (endpoint q z)) ≤ Real.exp (K * T) * M * ‖z‖ := by
  have hM := (abs_nonneg _).trans (hb 0 (left_mem_Icc.mpr hT.le))
  have hc : ∀ n, ContinuousOn (lowDatum K p (endpoint q z) n) (Icc 0 T) := by
    intro n
    unfold lowDatum
    by_cases hn : K < n.natAbs
    · simp only [if_pos hn]
      exact continuousOn_const
    · simp only [if_neg hn]
      exact hp.continuousOn.smul continuousOn_const
  have hsup : ∀ n, stripModeSup T (stripFreq n) (lowDatum K p (endpoint q z) n) ≤
      Real.exp (K * T) * M * ‖endpoint q z n‖ := by
    intro n
    apply stripModeSup_le hT
    intro x hx
    by_cases hn : K < n.natAbs
    · simp only [lowDatum, if_pos hn, norm_zero, mul_zero]
      positivity
    · have hd : stripDepth T x ≤ T := (min_le_left _ _).trans hx.2
      have hw : stripWeight T (stripFreq n) x ≤ Real.exp (K * T) :=
        Real.exp_le_exp.mpr (mul_le_mul (low_frequency (le_of_not_gt hn)) hd
          (stripDepth_nonneg hx) (Nat.cast_nonneg _))
      rw [lowDatum, if_neg hn, norm_smul, Real.norm_eq_abs, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hw (hb x hx) (abs_nonneg _) (Real.exp_pos _).le) (norm_nonneg _)
  have h := strip_l2_bound (v := stripColumn T q (lowDatum K p (endpoint q z)))
    (C := Real.exp (K * T) * M) (by positivity) (endpoint_summable q z) (by
      intro n
      refine ⟨stripColumn_nonneg hT q hc n, ?_⟩
      rw [stripColumn, mul_left_comm (Real.exp _ * M)]
      exact mul_le_mul_of_nonneg_left (hsup n) (pow_nonneg (stripBracket_nonneg n) q))
  exact ⟨⟨hc, h.1⟩, h.2.trans_eq (by rw [endpoint_norm])⟩

def lowDatumOp (hT : 0 < T) (q K : ℕ) {p : ℝ → ℝ} {M : ℝ}
    (hp : Continuous p) (hb : ∀ x ∈ Icc 0 T, |p x| ≤ M) :
    StripEndpoint →L[ℂ] StripPacked T := by
  let H := lowDatum_bound hT q K hp hb
  let L : StripEndpoint →ₗ[ℂ] StripPacked T :=
    { toFun := fun z => pack hT (H z).1
      map_add' := by
        intro z w
        apply raw_ext q
        intro n x hx
        rw [raw_pack _ _ _ hx, raw_add, raw_pack _ _ _ hx, raw_pack _ _ _ hx, endpoint_add]
        by_cases hn : K < n.natAbs <;> simp [lowDatum, hn, smul_add]
      map_smul' := by
        intro c z
        apply raw_ext q
        intro n x hx
        rw [RingHom.id_apply, raw_pack _ _ _ hx, raw_smul, raw_pack _ _ _ hx, endpoint_smul]
        by_cases hn : K < n.natAbs
        · simp [lowDatum, hn]
        · simp only [lowDatum, if_neg hn]
          exact smul_comm _ c _ }
  refine L.mkContinuous (Real.exp (K * T) * M) (fun z => ?_)
  change ‖pack hT (H z).1‖ ≤ _
  rw [pack_norm]
  exact (H z).2

theorem raw_lowDatumOp (hT : 0 < T) (q K : ℕ) {p : ℝ → ℝ} {M : ℝ}
    (hp : Continuous p) (hb : ∀ x ∈ Icc 0 T, |p x| ≤ M)
    (z : StripEndpoint) (n : ℤ) {x : ℝ} (hx : x ∈ Icc 0 T) :
    raw q (lowDatumOp hT q K hp hb z) n x = lowDatum K p (endpoint q z) n x :=
  raw_pack hT (lowDatum_bound hT q K hp hb z).1 n hx

def datumValue (hT : 0 < T) (q K : ℕ) : StripEndpoint →L[ℝ] StripPacked T :=
  (lowDatumOp hT q K (p := fun _ => 1) (M := 1) continuous_const
    (fun _ _ => (abs_one : |(1 : ℝ)| = 1).le)).restrictScalars ℝ

private theorem slope_bound (x : ℝ) (hx : x ∈ Icc 0 T) : |x - T| ≤ T := by
  rw [abs_of_nonpos (sub_nonpos.mpr hx.2)]
  linarith [hx.1]

def datumSlope (hT : 0 < T) (q K : ℕ) : StripEndpoint →L[ℝ] StripPacked T :=
  (lowDatumOp hT q K (p := fun x => x - T) (M := T) (by fun_prop)
    slope_bound).restrictScalars ℝ

theorem raw_datumValue (hT : 0 < T) (q K : ℕ)
    (z : StripEndpoint) (n : ℤ) {x : ℝ} (hx : x ∈ Icc 0 T) :
    raw q (datumValue hT q K z) n x = if K < n.natAbs then 0 else endpoint q z n := by
  have h := raw_lowDatumOp hT q K (p := fun _ => 1) (M := 1) continuous_const
    (fun _ _ => (abs_one : |(1 : ℝ)| = 1).le) z n hx
  simpa only [lowDatum, one_smul] using! h

theorem raw_datumSlope (hT : 0 < T) (q K : ℕ)
    (d : StripEndpoint) (n : ℤ) {x : ℝ} (hx : x ∈ Icc 0 T) :
    raw q (datumSlope hT q K d) n x = if K < n.natAbs then 0 else (x - T) • endpoint q d n :=
  raw_lowDatumOp hT q K (p := fun x => x - T) (M := T) (by fun_prop) slope_bound d n hx

end StripPacked
end FPW

end
