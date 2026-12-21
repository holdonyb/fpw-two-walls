import FPW.StripAlgebra
import FPW.ModeBanach
import FPW.WallRecovery

/-!
# From the weighted strip to the projected wall equation

A signed coefficient of `exp(-iθ) V(L,θ) / d` comes from mode `j+1` of the
middle trace. The zero output keeps only the real part. In the pair indexed
by `n : ℕ`, the physical input orders of V are `n+2` and `-n`.
-/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal ComplexConjugate NNReal

namespace FPW.WallProjection

open ModeBlock ModeBanach

/-- This sequence contains the polynomial and exponential weights. -/
abbrev Full := lp (fun _ : ℤ => ℂ) 2

private theorem full_iff {z : ℤ → ℂ} :
    Memℓp z 2 ↔ Summable (fun n => ‖z n‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (memℓp_gen_iff (p := 2) (f := z) (by norm_num))

private theorem full_sq (z : Full) : ‖z‖ ^ 2 = ∑' n, ‖z n‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.norm_rpow_eq_tsum (p := 2) (by norm_num) z

def freq (n : ℕ) : ℤ := (n : ℤ) + 1

private theorem freq_ne (n : ℕ) : freq n ≠ 0 := by unfold freq; omega

private theorem freq_inj : Function.Injective freq := by
  intro n m h
  unfold freq at h
  omega

private theorem neg_freq_inj : Function.Injective (fun n => -freq n) :=
  fun _ _ h => freq_inj (neg_injective h)

def paired (z : Full) (n : ℕ) : Pair := (z (freq n), conj (z (-freq n)))

private theorem paired_bound (z : Full) :
    Summable (fun n => ‖paired z n‖ ^ 2) ∧
      (∑' n, ‖paired z n‖ ^ 2) ≤ 2 * ‖z‖ ^ 2 := by
  let f (j : ℤ) := ‖z j‖ ^ 2
  have hf : Summable f := full_iff.mp (lp.memℓp z)
  have h₁ : Summable (fun n => f (freq n)) := hf.comp_injective freq_inj
  have h₂ : Summable (fun n => f (-freq n)) := hf.comp_injective neg_freq_inj
  have hbound (n : ℕ) : ‖paired z n‖ ^ 2 ≤ f (freq n) + f (-freq n) := by
    simpa only [f, paired, Complex.norm_conj] using (pair_sq_bounds (paired z n)).1
  have hs := Summable.of_nonneg_of_le (fun n => sq_nonneg _) hbound (h₁.add h₂)
  refine ⟨hs, (hs.tsum_le_tsum hbound (h₁.add h₂)).trans ?_⟩
  rw [h₁.tsum_add h₂, two_mul, full_sq z]
  exact add_le_add (tsum_comp_le_tsum_of_inj hf (fun _ => sq_nonneg _) freq_inj)
    (tsum_comp_le_tsum_of_inj hf (fun _ => sq_nonneg _) neg_freq_inj)

private def tailMap : Full →L[ℝ] Tail := by
  let A : Full →ₗ[ℝ] Tail :=
    { toFun := fun z => ⟨paired z, tail_iff.mpr (paired_bound z).1⟩
      map_add' := by
        intro z w
        apply lp.ext
        funext n
        change paired (z+w) n = paired z n + paired w n
        simp [paired]
      map_smul' := by
        intro c z
        apply lp.ext
        funext n
        change paired (c • z) n = c • paired z n
        simp [paired, Complex.real_smul] }
  apply A.mkContinuous 2
  intro z
  have hh : ‖A z‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 := by
    rw [tail_norm_sq]
    exact (paired_bound z).2
  nlinarith [norm_nonneg (A z), norm_nonneg z, sq_nonneg ‖z‖]

/-- Delete only the imaginary part of the zero mode. -/
def project : Full →L[ℝ] Space :=
  (Complex.reCLM.comp (lp.evalCLM ℝ (fun _ : ℤ => ℂ) 2 0)).prod tailMap

theorem project_mean (z : Full) : (project z).1 = (z 0).re := rfl

theorem project_pair (z : Full) (n : ℕ) :
    (project z).2 n = (z (freq n), conj (z (-freq n))) := rfl

/-- Exact kernel on the signed weighted sequence space. -/
theorem project_eq_zero_iff (z : Full) :
    project z = 0 ↔ ∃ c : ℝ, ∀ j : ℤ, z j = if j = 0 then (c : ℂ) * Complex.I else 0 := by
  constructor
  · intro h
    have hm : (z 0).re = 0 := congrArg Prod.fst h
    have hp (n : ℕ) : (z (freq n), conj (z (-freq n))) = (0, 0) := by
      rw [← project_pair, h]
      rfl
    refine ⟨(z 0).im, ?_⟩
    intro j
    by_cases hj : j = 0
    · subst j
      simpa only [hm, Complex.ofReal_zero, zero_add, if_true] using
        (Complex.re_add_im (z 0)).symm
    rw [if_neg hj]
    cases j with
    | ofNat m =>
      cases m with
      | zero => exact (hj rfl).elim
      | succ n => exact congrArg Prod.fst (hp n)
    | negSucc n =>
      rw [Int.negSucc_eq]
      have hh : conj (z (-freq n)) = 0 := congrArg Prod.snd (hp n)
      simpa only [map_zero, starRingEnd_self_apply, freq] using congrArg conj hh
  · rintro ⟨c, hc⟩
    refine Prod.ext ?_ (lp.ext (funext fun n => ?_))
    · rw [project_mean, hc]
      simp
    · rw [project_pair, hc, hc]
      simp [freq_ne]

variable {L : ℝ}

private theorem mid_mem (hL : 0 < L) : L ∈ Icc 0 (2 * L) := ⟨hL.le, by linarith⟩

/-- The actual unweighted coefficient of V at the middle circle. -/
def middle (hL : 0 < L) (s : ℕ) (j : ℤ) : StripPacked (2*L) →L[ℝ] ℂ :=
  (StripPacked.weight (2*L) s j L)⁻¹ •
    ((ContinuousMap.evalCLM ℝ (⟨L, mid_mem hL⟩ : Icc (0 : ℝ) (2*L))).comp
      (lp.evalCLM ℝ (fun _ : ℤ => C(Icc (0 : ℝ) (2*L), ℂ)) 2 j))

theorem middle_apply (hL : 0 < L) (s : ℕ) (j : ℤ) (U : StripPacked (2*L)) :
    middle hL s j U = StripPacked.raw s U j L :=
  (StripPacked.raw_at s U j (mid_mem hL)).symm

/-- A physical coefficient after the frequency shift, before projection. -/
def residual (hL : 0 < L) (s : ℕ) (d : ℝ) (j : ℤ) : StripPacked (2*L) →L[ℝ] ℂ :=
  d⁻¹ • middle hL s (j+1)

theorem residual_apply (hL : 0 < L) (s : ℕ) (d : ℝ) (j : ℤ) (U : StripPacked (2*L)) :
    residual hL s d j U = StripPacked.raw s U (j+1) L / (d : ℂ) := by
  change d⁻¹ • middle hL s (j+1) U = _
  rw [middle_apply, Complex.real_smul, Complex.ofReal_inv, div_eq_mul_inv, mul_comm]

private theorem shift_weight (hL : 0 < L) (s : ℕ) (j : ℤ) :
    StripPacked.weight (2*L) s j L ≤
      (2 ^ s * Real.exp L) * StripPacked.weight (2*L) s (j+1) L := by
  have hb : stripBracket j ≤ 2 * stripBracket (j+1) := by
    have hsq : stripBracket j ^ 2 ≤ (2 * stripBracket (j+1)) ^ 2 := by
      rw [mul_pow, stripBracket_sq, stripBracket_sq]
      push_cast
      nlinarith [sq_nonneg ((j : ℝ) + 1), sq_nonneg ((j : ℝ) + 2)]
    nlinarith [stripBracket_nonneg j, stripBracket_nonneg (j+1)]
  have hf : stripFreq j ≤ 1 + stripFreq (j+1) := by
    rw [stripFreq_eq, stripFreq_eq, Int.cast_add, Int.cast_one]
    have h := abs_sub ((j : ℝ) + 1) 1
    simpa only [add_sub_cancel_right, abs_one, add_comm] using h
  have he : Real.exp (stripFreq j * L) ≤ Real.exp L * Real.exp (stripFreq (j+1) * L) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right hf hL.le]
  simp only [StripPacked.weight, stripWeight, stripDepth_middle]
  refine (mul_le_mul (pow_le_pow_left₀ (stripBracket_nonneg _) hb s) he
    (Real.exp_pos _).le (pow_nonneg (mul_nonneg zero_le_two (stripBracket_nonneg _)) _)).trans_eq ?_
  rw [mul_pow]
  ring

private def weighted (hL : 0 < L) (s : ℕ) (d : ℝ) (j : ℤ) :
    StripPacked (2*L) →L[ℝ] ℂ :=
  StripPacked.weight (2*L) s j L • residual hL s d j

def shiftBound (L : ℝ) (s : ℕ) (d : ℝ) := (2 ^ s * Real.exp L) * |d⁻¹|

private theorem weighted_le (hL : 0 < L) (s : ℕ) (d : ℝ) (U : StripPacked (2*L)) (j : ℤ) :
    ‖weighted hL s d j U‖ ≤ shiftBound L s d * ‖U (j+1)‖ := by
  have hm : StripPacked.weight (2*L) s (j+1) L * ‖middle hL s (j+1) U‖ ≤ ‖U (j+1)‖ := by
    rw [middle_apply, ← StripPacked.raw_column (by linarith : 0 < 2*L) s U (j+1)]
    unfold stripColumn StripPacked.weight
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_stripModeSup _
      (StripPacked.raw_continuous s U (j+1)) (mid_mem hL))
      (pow_nonneg (stripBracket_nonneg _) _)
  change ‖StripPacked.weight (2*L) s j L • d⁻¹ • middle hL s (j+1) U‖ ≤ _
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (StripPacked.weight_pos ..).le, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right (shift_weight hL s j)
    (mul_nonneg (abs_nonneg _) (norm_nonneg _))).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hm
    (show 0 ≤ shiftBound L s d by unfold shiftBound; positivity))
  unfold shiftBound
  ring

set_option maxHeartbeats 600000 in
private theorem weighted_bound (hL : 0 < L) (s : ℕ) (d : ℝ) (U : StripPacked (2*L)) :
    Summable (fun j => ‖weighted hL s d j U‖ ^ 2) ∧
      Real.sqrt (∑' j, ‖weighted hL s d j U‖ ^ 2) ≤ shiftBound L s d * ‖U‖ := by
  have ht : 0 < 2*L := by linarith
  have hsum : Summable (fun j => ‖U j‖ ^ 2) := by
    have hu := (StripPacked.raw_mem ht s U).2
    simp only [StripPacked.raw_column ht] at hu
    exact hu
  have hshift : Summable (fun j : ℤ => ‖U (j+1)‖ ^ 2) :=
    (Equiv.addRight (1 : ℤ)).summable_iff.mpr hsum
  have h := strip_l2_bound (u := fun j => ‖U (j+1)‖)
    (v := fun j => ‖weighted hL s d j U‖) (C := shiftBound L s d)
    (by unfold shiftBound; positivity) hshift
    (fun j => ⟨norm_nonneg _, weighted_le hL s d U j⟩)
  refine ⟨h.1, h.2.trans_eq ?_⟩
  have he : (∑' j : ℤ, ‖U (j+1)‖ ^ 2) = ∑' j, ‖U j‖ ^ 2 :=
    (Equiv.addRight (1 : ℤ)).tsum_eq (fun j => ‖U j‖ ^ 2)
  rw [he, StripPacked.norm_eq U]

/-- Full, signed, weighted residual. There is no loss in the Sobolev order
or in the exponential bandwidth at either end of the trace. -/
def shift (hL : 0 < L) (s : ℕ) (d : ℝ) : StripPacked (2*L) →L[ℝ] Full := by
  let A : StripPacked (2*L) →ₗ[ℝ] Full :=
    { toFun := fun U => ⟨fun j => weighted hL s d j U,
        full_iff.mpr (weighted_bound hL s d U).1⟩
      map_add' := fun U W => lp.ext (funext fun j => (weighted hL s d j).map_add U W)
      map_smul' := fun c U => lp.ext (funext fun j => (weighted hL s d j).map_smul c U) }
  apply A.mkContinuous (shiftBound L s d)
  intro U
  have he := full_sq (A U)
  rw [← Real.sqrt_sq (norm_nonneg (A U)), he]
  exact (weighted_bound hL s d U).2

theorem shift_apply (hL : 0 < L) (s : ℕ) (d : ℝ) (U : StripPacked (2*L)) (j : ℤ) :
    shift hL s d U j = StripPacked.weight (2*L) s j L • residual hL s d j U := rfl

theorem shift_le (hL : 0 < L) (s : ℕ) (d : ℝ) (U : StripPacked (2*L)) :
    ‖shift hL s d U‖ ≤ shiftBound L s d * ‖U‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (shift hL s d U)), full_sq]
  exact (weighted_bound hL s d U).2

/-- The real-linear operator applied to the solved strip. -/
def traceMap (hL : 0 < L) (s : ℕ) (d : ℝ) : StripPacked (2*L) →L[ℝ] Space :=
  project.comp (shift hL s d)

private theorem weight_zero (L : ℝ) (s : ℕ) : StripPacked.weight (2*L) s 0 L = 1 := by
  simp [StripPacked.weight, stripWeight, stripFreq, stripBracket]

private theorem weight_pos_freq (L : ℝ) (s n : ℕ) :
    StripPacked.weight (2*L) s (freq n) L = weight s n * scale L (n+1) := by
  simp [StripPacked.weight, stripWeight, stripBracket, stripDepth_middle,
    stripFreq, weight, scale, freq]
  exact Or.inl (Or.inl (by positivity))

private theorem weight_neg_freq (L : ℝ) (s n : ℕ) :
    StripPacked.weight (2*L) s (-freq n) L = weight s n * scale L (n+1) := by
  rw [← weight_pos_freq]
  simp [StripPacked.weight, stripBracket, stripFreq]

theorem traceMap_mean (hL : 0 < L) (s : ℕ) (d : ℝ) (U : StripPacked (2*L)) :
    (traceMap hL s d U).1 = (StripPacked.raw s U 1 L / (d : ℂ)).re := by
  change (shift hL s d U 0).re = _
  rw [shift_apply, weight_zero, one_smul, residual_apply, zero_add]

/-- Recover the two physical, unconjugated coefficients fed to (5). -/
theorem traceMap_output (hL : 0 < L) (s : ℕ) (d : ℝ) (U : StripPacked (2*L)) (n : ℕ) :
    output L (weight s) n (traceMap hL s d U) =
      (StripPacked.raw s U ((n : ℤ)+2) L / (d : ℂ),
        StripPacked.raw s U (-(n : ℤ)) L / (d : ℂ)) := by
  let z : Pair := (residual hL s d (freq n) U, residual hL s d (-freq n) U)
  let S := outputChart (scale_pos L (n+1)).ne'
  have he : (traceMap hL s d U).2 n = weight s n • S z := by
    change (shift hL s d U (freq n), conj (shift hL s d U (-freq n))) =
      weight s n • packOutput (scale L (n+1)) z
    rw [shift_apply, shift_apply, weight_pos_freq, weight_neg_freq]
    apply Prod.ext <;> simp [packOutput, z, Complex.real_smul, mul_assoc]
  rw [output_apply, he, inv_smul_smul₀ (weight_pos s n).ne']
  change S.symm (S z) = _
  rw [S.symm_apply_apply]
  unfold z
  rw [residual_apply, residual_apply, show freq n + 1 = (n : ℤ) + 2 by unfold freq; omega,
    show -freq n + 1 = -(n : ℤ) by unfold freq; omega]

/-- A zero projected residual leaves exactly a purely imaginary constant in
the shifted series. All weights are nonzero, including the unit zero weight. -/
theorem traceMap_zero_iff (hL : 0 < L) (s : ℕ) (d : ℝ) (U : StripPacked (2*L)) :
    traceMap hL s d U = 0 ↔
    ∃ c : ℝ, ∀ j : ℤ, residual hL s d j U = if j = 0 then (c : ℂ) * Complex.I else 0 := by
  change project (shift hL s d U) = 0 ↔ _
  rw [project_eq_zero_iff]
  apply exists_congr
  intro c
  apply forall_congr'
  intro j
  rw [shift_apply]
  by_cases hj : j = 0
  · subst j
    rw [weight_zero, one_smul]
  · rw [if_neg hj, smul_eq_zero, or_iff_right (StripPacked.weight_pos ..).ne']

/-- Back in the unshifted field the surviving angular order is one. -/
theorem traceMap_kernel (hL : 0 < L) (s : ℕ) {d : ℝ} (hd : d ≠ 0)
    (U : StripPacked (2*L)) :
    traceMap hL s d U = 0 ↔ ∃ c : ℝ, ∀ j : ℤ,
      StripPacked.raw s U j L = if j = 1 then (d : ℂ) * (c : ℂ) * Complex.I else 0 := by
  rw [traceMap_zero_iff]
  have hd' : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  apply exists_congr
  intro c
  constructor
  · intro h j
    have he := h (j-1)
    rw [residual_apply, sub_add_cancel, div_eq_iff hd'] at he
    rw [he]
    by_cases hj : j = 1
    · rw [if_pos (sub_eq_zero.mpr hj), if_pos hj]
      ring
    · rw [if_neg (mt sub_eq_zero.mp hj), if_neg hj, zero_mul]
  · intro h j
    rw [residual_apply, h, div_eq_iff hd']
    by_cases hj : j = 0
    · rw [if_pos (by omega : j + 1 = 1), if_pos hj]
      ring
    · rw [if_neg (by omega : j + 1 ≠ 1), if_neg hj, zero_mul]

/-- The full, unshifted middle value expanded in signed angular modes. -/
def middleValue (L : ℝ) (s : ℕ) (U : StripPacked (2*L)) (θ : ℝ) : ℂ :=
  ∑' j : ℤ, StripPacked.raw s U j L * wallPhase θ ^ j

theorem middleValue_summable (hL : 0 < L) {s : ℕ} (hs : 1 ≤ s)
    (U : StripPacked (2*L)) (θ : ℝ) :
    Summable (fun j : ℤ => ‖StripPacked.raw s U j L * wallPhase θ ^ j‖) := by
  have hp : ‖wallPhase θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  simp only [norm_mul, norm_zpow, hp, one_zpow, mul_one]
  exact StripPacked.summable_raw (by linarith : 0 < 2*L) hs U (mid_mem hL)

theorem middleValue_one_mode (s : ℕ) (U : StripPacked (2*L)) {z : ℂ}
    (hmode : ∀ j : ℤ, StripPacked.raw s U j L = if j = 1 then z else 0)
    (θ : ℝ) : middleValue L s U θ = z * wallPhase θ := by
  unfold middleValue
  rw [tsum_eq_single (1 : ℤ)]
  · simp [hmode]
  · intro j hj
    simp [hmode, hj]

/-- The coefficient-level projection and the integrated flux give pointwise
vanishing on the entire circle, not only a statement about almost every angle. -/
theorem traceMap_flux (hL : 0 < L) (s : ℕ) {d : ℝ} (hd : d ≠ 0)
    (U : StripPacked (2*L)) (μ : Measure ℝ) (q : ℝ → ℂ)
    (hzero : traceMap hL s d U = 0)
    (hproj : (∫ θ, conj (wallPhase θ) * q θ ∂μ).re ≠ 0)
    (hflux : (∫ θ, conj (middleValue L s U θ) * q θ ∂μ).im = 0) :
    (∀ j, StripPacked.raw s U j L = 0) ∧ (∀ θ, middleValue L s U θ = 0) := by
  obtain ⟨c, hc⟩ := (traceMap_kernel hL s hd U).mp hzero
  have hu := middleValue_one_mode s U hc
  have hc₀ := (wallResidual_zero μ (middleValue L s U) q d c hd
    (ae_of_all μ hu) hproj hflux).1
  constructor
  · intro j
    simp [hc j, hc₀]
  · intro θ
    simp [hu θ, hc₀]

section Composition

variable {V : Type*}

/-- The solved strip field is generally nonlinear in (shape, incident field).
Only the final trace, shift and projection operator is linear. -/
def equation (hL : 0 < L) (s : ℕ) (d : ℝ) (U : Space × V → StripPacked (2*L)) :
    Space × V → Space := traceMap hL s d ∘ U

theorem equation_analyticAt [NormedAddCommGroup V] [NormedSpace ℝ V] (hL : 0 < L) (s : ℕ) (d : ℝ)
    {U : Space × V → StripPacked (2*L)} {p : Space × V} (hU : AnalyticAt ℝ U p) :
    AnalyticAt ℝ (equation hL s d U) p :=
  ((traceMap hL s d).analyticAt _).comp hU

theorem equation_zero (hL : 0 < L) (s : ℕ) (d : ℝ)
    {U : Space × V → StripPacked (2*L)} {p : Space × V}
    (hzero : ∀ j : ℤ, StripPacked.raw s (U p) j L = 0) :
    equation hL s d U p = 0 := by
  apply (traceMap_zero_iff hL s d (U p)).mpr
  refine ⟨0, fun j => ?_⟩
  simp [residual_apply, hzero]

/-- Sufficient directional information on the physical middle trace.
This tests the unprojected mean and both *unconjugated* physical coefficients,
without assuming a derivative in the weighted output space. -/
structure MiddleDirections (L b C d : ℝ) (R : ℕ → ℂ) (s : ℕ)
    (U : Space × V → StripPacked (2*L)) (v₀ : V) : Prop where
  mean : ∀ x : Space, HasDerivAt
    (fun t : ℝ => StripPacked.raw s (U (t • x, v₀)) 1 L / (d : ℂ))
    (meanRaw b C R x.1) 0
  modes : ∀ (x : Space) (n : ℕ), HasDerivAt
    (fun t : ℝ =>
      (StripPacked.raw s (U (t • x, v₀)) ((n : ℤ) + 2) L / (d : ℂ),
       StripPacked.raw s (U (t • x, v₀)) (-(n : ℤ)) L / (d : ℂ)))
    (formulaFive b C R n (displacements (scale L (n+1)) (input L (weight s) n x))) 0

theorem equation_directions {b C d : ℝ} {R : ℕ → ℂ} {s : ℕ}
    {U : Space × V → StripPacked (2*L)} {v₀ : V}
    (h : Transfer L b C R) (hd : MiddleDirections L b C d R s U v₀) :
    DirectionalFormula L b C R (weight s) (equation h.gap s d U) v₀ := by
  constructor
  · intro x
    let m : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM
    have hm : m (meanRaw b C R x.1) = meanRaw b C R x.1 := by
      rw [← shape_mean h x]
      simp [m]
    have hder := m.hasFDerivAt.comp_hasDerivAt 0 (hd.mean x)
    rw [hm] at hder
    simp only [equation, Function.comp_apply, traceMap_mean]
    exact hder
  · intro x n
    simp only [equation, Function.comp_apply, traceMap_output]
    exact hd.modes x n

/-- Local solution and a pointwise flux test for every selected background. -/
theorem implicit_of_middle [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {b C d : ℝ} {R : ℕ → ℂ} {s : ℕ}
    {U : Space × V → StripPacked (2*L)} {v₀ : V}
    (h : Transfer L b C R) (hd : d ≠ 0) (hU : AnalyticAt ℝ U (0, v₀))
    (hzero : ∀ j : ℤ, StripPacked.raw s (U (0, v₀)) j L = 0)
    (hmodes : MiddleDirections L b C d R s U v₀) :
    ∃ (G : V → Space) (r δ : ℝ) (K : ℝ≥0),
      IsImplicitWall (equation h.gap s d U) v₀ G r δ K ∧
      ∀ v ∈ Metric.ball v₀ δ, ∀ (μ : Measure ℝ) (q : ℝ → ℂ),
        (∫ θ, conj (wallPhase θ) * q θ ∂μ).re ≠ 0 →
        (∫ θ, conj (middleValue L s (U (G v, v)) θ) * q θ ∂μ).im = 0 →
        (∀ j, StripPacked.raw s (U (G v, v)) j L = 0) ∧
        (∀ θ, middleValue L s (U (G v, v)) θ = 0) := by
  obtain ⟨G, r, δ, K, hG⟩ := implicitWall_of_modes h (weight_pos s)
    (equation_analyticAt h.gap s d hU) (equation_zero h.gap s d hzero)
    (equation_directions h hmodes)
  exact ⟨G, r, δ, K, hG, fun v hv μ q =>
    traceMap_flux h.gap s hd (U (G v, v)) μ q (hG.projected_zero v hv)⟩

end Composition

end FPW.WallProjection
