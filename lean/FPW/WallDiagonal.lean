import FPW.CircleSelf
import FPW.GrafCircle
import FPW.BesselFirst

/-!
# The central circular single layer as an isomorphism

Fourier coefficients use normalized angle measure. The target splits into
the constant mode and the homogeneous H¹ norm of the mean-zero part.
-/
noncomputable section
namespace FPW.WallDiagonal

open CircleSelf MeasureTheory AddCircle Set Filter
open scoped Real Topology ENNReal

local instance : Fact (0 < (2 : ℝ) * π) := ⟨by positivity⟩

/-- The zero mode has weight 1. Other modes have weight |n|. -/
def weight (n : ℕ) : ℂ := if n = 0 then 1 else ↑n

theorem weight_ne (n : ℕ) : weight n ≠ 0 := by
  unfold weight
  split
  · exact one_ne_zero
  · exact Nat.cast_ne_zero.mpr ‹n ≠ 0›

private def encodeLinear : Trace →ₗ[ℂ] LogCircleSeq where
  toFun q := lp.single 2 0 q.1 + q.2.val.2
  map_add' q r := by
    change lp.single 2 0 (q.1 + r.1) + (q.2.val.2 + r.2.val.2) =
      (lp.single 2 0 q.1 + q.2.val.2) + (lp.single 2 0 r.1 + r.2.val.2)
    rw [lp.single_add]
    abel
  map_smul' c q := by
    change lp.single 2 0 (c • q.1) + (c • q.2.val.2) =
      c • (lp.single 2 0 q.1 + q.2.val.2)
    rw [lp.single_smul, smul_add]

private def encode : Trace →L[ℂ] LogCircleSeq :=
  encodeLinear.mkContinuous 2 (by
    intro q
    change ‖lp.single 2 0 q.1 + q.2.val.2‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    rw [lp.norm_single (by norm_num), ← logCircleTrace_norm, two_mul ‖q‖, Prod.norm_def]
    exact add_le_add (le_max_left _ _) (le_max_right _ _))

private theorem encode_zero (q : Trace) : encode q 0 = q.1 := by
  change (lp.single 2 0 q.1 + q.2.val.2 : LogCircleSeq) 0 = _
  rw [lp.coeFn_add, Pi.add_apply, lp.single_apply, Pi.single_eq_same,
    (logCircleTrace_data q.2).2, logCircleWeighted, (logCircleTrace_data q.2).1,
    mul_zero, add_zero]

private theorem encode_nonzero (q : Trace) {n : ℤ} (hn : n ≠ 0) :
    encode q n = (n.natAbs : ℂ) * fourierCoeff q.2.val.1 n := by
  change (lp.single 2 0 q.1 + q.2.val.2 : LogCircleSeq) n = _
  rw [lp.coeFn_add, Pi.add_apply, lp.single_apply, Pi.single_eq_of_ne hn, zero_add,
    (logCircleTrace_data q.2).2, logCircleWeighted]

private theorem encode_inj : Function.Injective encode := by
  intro q r he
  apply Prod.ext
  · rw [← encode_zero, ← encode_zero, he]
  apply logCircleTrace_ext
  apply (@fourierBasis (2 * π) _).repr.injective
  apply lp.ext
  funext n
  rw [fourierBasis_repr, fourierBasis_repr]
  by_cases hn : n = 0
  · rw [hn, (logCircleTrace_data q.2).1, (logCircleTrace_data r.2).1]
  have h : (n.natAbs : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply mul_left_cancel₀ h
  rw [← encode_nonzero q hn, ← encode_nonzero r hn, he]

private theorem encode_surj : Function.Surjective encode := by
  intro y
  let z : LogCircleSeq := y - lp.single 2 0 (y 0)
  let f : LogCircleL2 := (@fourierBasis (2 * π) _).repr.symm z
  have hf : fourierCoeff f 0 = 0 := by
    rw [← fourierBasis_repr, show fourierBasis.repr f = z from
      LinearIsometryEquiv.apply_symm_apply _ _, show z = y - lp.single 2 0 (y 0) from rfl,
      lp.coeFn_sub, Pi.sub_apply, lp.single_apply, Pi.single_eq_same, sub_self]
  let q := logCircleToTraces (-2) ⟨f,hf⟩
  have hq : q.val.2 = z := by
    change logCircleGradient (logCircleScaled (-2) f) (logCircleScaled_H1 _ hf) = z
    rw [logCircleGradient_scaled (-2) hf, show -((-2:ℂ) / 2) = 1 by norm_num, one_smul]
    exact LinearIsometryEquiv.apply_symm_apply _ _
  refine ⟨(y 0, q), ?_⟩
  change (lp.single 2 0 (y 0) + q.val.2 : LogCircleSeq) = y
  rw [hq]
  exact add_sub_cancel _ _

/-- Weighted Fourier coordinates for the full split trace. -/
def coordinates : Trace ≃L[ℂ] LogCircleSeq :=
  ContinuousLinearEquiv.ofBijective encode (LinearMap.ker_eq_bot.mpr encode_inj)
    (LinearMap.range_eq_top.mpr encode_surj)

theorem trace_coeff (q : Trace) (n : ℤ) :
    fourierCoeff (trace q) n = if n = 0 then q.1 else fourierCoeff q.2.val.1 n := by
  have h : (fun _ : LogTheta => q.1) = (fun t : LogTheta => q.1 * fourier 0 t) := by
    funext t
    rw [fourier_zero, mul_one]
  change fourierCoeff ((fun _ : LogTheta => q.1) + ⇑q.2.val.1) n = _
  rw [fourierCoeff.add (integrable_const _) ((Lp.memLp _).integrable (by norm_num)),
    Pi.add_apply, h, fourierCoeff.const_mul, fourierCoeff_fourier]
  by_cases hn : n = 0
  · rw [hn, Pi.single_eq_same, mul_one, (logCircleTrace_data q.2).1, add_zero, if_pos rfl]
  · rw [Pi.single_eq_of_ne hn, mul_zero, zero_add, if_neg hn]

theorem coordinates_apply (q : Trace) (n : ℤ) :
    coordinates q n = weight n.natAbs * fourierCoeff (trace q) n := by
  change encode q n = _
  rw [trace_coeff]
  by_cases hn : n = 0
  · simp [hn, weight, encode_zero]
  · rw [encode_nonzero _ hn, if_neg hn, weight, if_neg (by omega : n.natAbs ≠ 0)]

/-! ## General diagonal maps on the Fourier sequence space -/

/-- Multiplication by a bounded sequence indexed by the absolute mode. -/
private def timesLinear (c : ℕ → ℂ) (K : ℝ) (hK : ∀ n, ‖c n‖ ≤ K) :
    LogCircleSeq →ₗ[ℂ] LogCircleSeq where
  toFun y := ⟨fun n => c n.natAbs * y n, by
    apply (lp.memℓp ((K:ℂ) • y)).mono'
    intro n
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg ((norm_nonneg _).trans (hK 0))]
    exact mul_le_mul_of_nonneg_right (hK _) (norm_nonneg _)⟩
  map_add' y z := by
    apply lp.ext
    funext n
    change c n.natAbs * (y n + z n) = c n.natAbs * y n + c n.natAbs * z n
    exact mul_add _ _ _
  map_smul' d y := by
    apply lp.ext
    funext n
    change c n.natAbs * (d * y n) = d * (c n.natAbs * y n)
    exact mul_left_comm _ _ _

private theorem times_bound (c : ℕ → ℂ) (K : ℝ) (hK : ∀ n, ‖c n‖ ≤ K) (y : LogCircleSeq) :
    ‖timesLinear c K hK y‖ ≤ K * ‖y‖ := by
  have h : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  calc
    ‖timesLinear c K hK y‖ ≤ ‖(K:ℂ) • y‖ := by
      apply lp.norm_mono (by norm_num)
      intro n
      change ‖c n.natAbs * y n‖ ≤ ‖(K:ℂ) * y n‖
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg h]
      exact mul_le_mul_of_nonneg_right (hK _) (norm_nonneg _)
    _ = _ := by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h]

/-- A bounded sequence that converges to a nonzero limit gives a bounded
automorphism provided it vanishes at no finite mode. -/
def times (c : ℕ → ℂ) (hc : ∀ n, c n ≠ 0) {l : ℂ}
    (ht : Tendsto c atTop (𝓝 l)) (hl : l ≠ 0) :
    LogCircleSeq ≃L[ℂ] LogCircleSeq :=
  let K := Classical.choose ht.norm.bddAbove_range
  let hK : ∀ n, ‖c n‖ ≤ K :=
    fun n => Classical.choose_spec ht.norm.bddAbove_range (mem_range_self n)
  let hti := ht.inv₀ hl
  let M := Classical.choose hti.norm.bddAbove_range
  let hM : ∀ n, ‖(c n)⁻¹‖ ≤ M :=
    fun n => Classical.choose_spec hti.norm.bddAbove_range (mem_range_self n)
  let e : LogCircleSeq ≃ₗ[ℂ] LogCircleSeq :=
    { timesLinear c K hK with
      invFun := timesLinear (fun n => (c n)⁻¹) M hM
      left_inv := by
        intro y
        apply lp.ext
        funext n
        change (c n.natAbs)⁻¹ * (c n.natAbs * y n) = y n
        exact inv_mul_cancel_left₀ (hc _) _
      right_inv := by
        intro y
        apply lp.ext
        funext n
        change c n.natAbs * ((c n.natAbs)⁻¹ * y n) = y n
        exact mul_inv_cancel_left₀ (hc _) _ }
  e.toContinuousLinearEquivOfBounds K M (times_bound c K hK)
    (times_bound (fun n => (c n)⁻¹) M hM)

theorem times_apply (c : ℕ → ℂ) (hc : ∀ n, c n ≠ 0) {l : ℂ}
    (ht : Tendsto c atTop (𝓝 l)) (hl : l ≠ 0) (y : LogCircleSeq) (n : ℤ) :
    times c hc ht hl y n = c n.natAbs * y n := rfl

/-- Diagonal isomorphism L² → H¹, including the constant mode. -/
def diagonal (μ : ℕ → ℂ) (hμ : ∀ n, μ n ≠ 0) {l : ℂ}
    (ht : Tendsto (fun n => weight n * μ n) atTop (𝓝 l)) (hl : l ≠ 0) :
    LogCircleL2 ≃L[ℂ] Trace :=
  ((@fourierBasis (2 * π) _).repr.toContinuousLinearEquiv.trans
    (times _ (fun n => mul_ne_zero (weight_ne n) (hμ n)) ht hl)).trans coordinates.symm

theorem diagonal_coeff (μ : ℕ → ℂ) (hμ : ∀ n, μ n ≠ 0) {l : ℂ}
    (ht : Tendsto (fun n => weight n * μ n) atTop (𝓝 l)) (hl : l ≠ 0)
    (f : LogCircleL2) (n : ℤ) :
    fourierCoeff (trace (diagonal μ hμ ht hl f)) n =
      μ n.natAbs * fourierCoeff f n := by
  apply mul_left_cancel₀ (weight_ne n.natAbs)
  rw [← coordinates_apply, diagonal, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.trans_apply,
    times_apply]
  change weight n.natAbs * μ n.natAbs * fourierBasis.repr f n = _
  rw [fourierBasis_repr, mul_assoc]

/-! ## The actual symbol at the first zero of J₁ -/

/-- Move exactly modes ±1 inside. No other source radius changes. -/
def sourceRadius (n : ℕ) : ℝ := if n = 1 then besselJ1First / 2 else besselJ1First

theorem inner_pos : 0 < besselJ1First / 2 := half_pos besselJ1_first_two.1

theorem inner_lt : besselJ1First / 2 < besselJ1First := half_lt_self besselJ1_first_two.1

def symbol (n : ℕ) : ℂ :=
  (besselJ n (sourceRadius n) : ℂ) * Hankel.order n besselJ1First

theorem symbol_ne (n : ℕ) : symbol n ≠ 0 := by
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr ?_)
    (Hankel.nicholsonFormula.ne_zero _ besselJ1_first_two.1)
  rcases n with _ | n
  · rw [besselJ_zero_eq, sourceRadius, if_neg (by decide : 0 ≠ (1:ℕ))]
    exact besselJ0_neg_at_first.ne
  rcases n with _ | n
  · rw [besselJ_one_eq, sourceRadius, if_pos rfl]
    exact besselJ1_first_two.2.2.2.2.2.2.1 _ ⟨inner_pos,inner_lt⟩
  · rw [sourceRadius, if_neg (by omega : n + 2 ≠ 1)]
    exact (besselJ_pos_at_first (by omega)).ne'

private theorem leading_succ (r : ℝ) (n : ℕ) :
    ((n+1 : ℕ) : ℝ) * besselLeading (n+1) r = r / 2 * Hankel.seriesScale r n := by
  unfold besselLeading Hankel.seriesScale
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have hn : ((n+1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'
  field_simp

theorem weight_order (r : ℝ) (n : ℕ) :
    ((n+1 : ℕ) : ℂ) * ((besselJ (n+1) r : ℂ) * Hankel.order (n+1) r) =
      (besselShape (n+1) r : ℂ) * Hankel.scaledOrder r n / 2 := by
  rw [besselJ, Complex.ofReal_mul, ← mul_assoc, ← mul_assoc,
    ← Complex.ofReal_natCast, ← Complex.ofReal_mul, leading_succ,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat, Hankel.scaledOrder]
  ring

theorem symbol_limit :
    Tendsto (fun n => weight n * symbol n) atTop
      (𝓝 (-(Hankel.prefactor * Hankel.beta) / 2)) := by
  have h := ((besselShape_tendsto besselJ1First).comp (tendsto_add_atTop_nat 1)).ofReal
  rw [Complex.ofReal_one] at h
  have h' := (h.mul (Hankel.large_order besselJ1_first_two.1)).div_const (2 : ℂ)
  rw [one_mul] at h'
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine h'.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  change (besselShape (n+1) besselJ1First : ℂ) * Hankel.scaledOrder besselJ1First n / 2 =
    weight (n+1) * symbol (n+1)
  rw [← weight_order, weight, if_neg (by omega : n+1 ≠ 0), symbol, sourceRadius,
    if_neg (by omega : n+1 ≠ 1)]

theorem symbol_limit_ne : -(Hankel.prefactor * Hankel.beta) / 2 ≠ 0 :=
  div_ne_zero (neg_ne_zero.mpr Hankel.wr_constant_ne) (by norm_num)

/-- Unconditional isomorphism for the central circular base point. -/
def equiv : LogCircleL2 ≃L[ℂ] Trace :=
  diagonal symbol symbol_ne symbol_limit symbol_limit_ne

theorem equiv_coeff (f : LogCircleL2) (n : ℤ) :
    fourierCoeff (trace (equiv f)) n = symbol n.natAbs * fourierCoeff f n :=
  diagonal_coeff symbol symbol_ne symbol_limit symbol_limit_ne f n

theorem inv_coeff (q : Trace) (n : ℤ) :
    fourierCoeff (equiv.symm q) n = fourierCoeff (trace q) n / symbol n.natAbs := by
  rw [eq_div_iff (symbol_ne _), mul_comm, ← equiv_coeff, ContinuousLinearEquiv.apply_symm_apply]

/-! ## Source projections and the physical integral -/

private def indicator (n : ℕ) : ℂ := if n = 1 then 1 else 0

private theorem indicator_bound (n : ℕ) : ‖indicator n‖ ≤ 1 := by
  unfold indicator
  split <;> simp

private def selected : LogCircleSeq →L[ℂ] LogCircleSeq :=
  (timesLinear indicator 1 indicator_bound).mkContinuous 1
    (times_bound indicator 1 indicator_bound)

/-- The projection on the resonant modes ±1. -/
def inner : LogCircleL2 →L[ℂ] LogCircleL2 :=
  let e := (@fourierBasis (2 * π) _).repr.toContinuousLinearEquiv
  e.symm.toContinuousLinearMap.comp (selected.comp e.toContinuousLinearMap)

/-- The complementary projection, retained on the source circle of radius a. -/
def outer : LogCircleL2 →L[ℂ] LogCircleL2 := ContinuousLinearMap.id ℂ _ - inner

theorem inner_coeff (f : LogCircleL2) (n : ℤ) :
    fourierCoeff (inner f) n = if n.natAbs = 1 then fourierCoeff f n else 0 := by
  rw [← fourierBasis_repr]
  change fourierBasis.repr ((@fourierBasis (2 * π) _).repr.symm
    (selected (fourierBasis.repr f))) n = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  change indicator n.natAbs * fourierBasis.repr f n = _
  rw [fourierBasis_repr, indicator]
  split <;> simp

theorem outer_coeff (f : LogCircleL2) (n : ℤ) :
    fourierCoeff (outer f) n = if n.natAbs = 1 then 0 else fourierCoeff f n := by
  rw [← fourierBasis_repr]
  change fourierBasis.repr (f - inner f) n = _
  rw [map_sub, lp.coeFn_sub, Pi.sub_apply, fourierBasis_repr, fourierBasis_repr, inner_coeff]
  split <;> simp

theorem outer_add_inner (f : LogCircleL2) : outer f + inner f = f :=
  sub_add_cancel f (inner f)

theorem inner_le (f : LogCircleL2) : ‖inner f‖ ≤ ‖f‖ := by
  rw [← (@fourierBasis (2 * π) _).repr.norm_map (inner f),
    ← (@fourierBasis (2 * π) _).repr.norm_map f]
  apply lp.norm_mono (by norm_num)
  intro n
  rw [fourierBasis_repr, fourierBasis_repr, inner_coeff]
  split <;> simp

theorem outer_le (f : LogCircleL2) : ‖outer f‖ ≤ ‖f‖ := by
  rw [← (@fourierBasis (2 * π) _).repr.norm_map (outer f),
    ← (@fourierBasis (2 * π) _).repr.norm_map f]
  apply lp.norm_mono (by norm_num)
  intro n
  rw [fourierBasis_repr, fourierBasis_repr, outer_coeff]
  split <;> simp

/-- The combined potential. Both layers have normalized Haar measure. -/
def layer (f : LogCircleL2) (x : ℂ) : ℂ :=
  layerField logCircleMeasure (diskSource 0 besselJ1First) (outer f) physicalH0 x +
  layerField logCircleMeasure (diskSource 0 (besselJ1First / 2)) (inner f) physicalH0 x

private theorem disk_continuous {s : ℝ} (hs : 0 < s) (f : LogCircleL2) :
    Continuous (layerField logCircleMeasure (diskSource 0 s) f physicalH0) := by
  rw [← Hankel.order_zero_physical]
  exact const_raw_disk_continuous Hankel.prefactor 0 hs (Lp.memLp f)

theorem layer_continuous (f : LogCircleL2) : Continuous (layer f) :=
  (disk_continuous besselJ1_first_two.1 (outer f)).add (disk_continuous inner_pos (inner f))

theorem layer_coeff (f : LogCircleL2) (n : ℤ) {r : ℝ} (hr : besselJ1First ≤ r) :
    fourierCoeff (fun u => layer f (diskSource 0 r u)) n =
      (besselJ n.natAbs (sourceRadius n.natAbs) : ℂ) * Hankel.order n.natAbs r *
      fourierCoeff f n := by
  have h₁ := (disk_continuous besselJ1_first_two.1 (outer f)).comp (diskSource_continuous 0 r)
  have h₂ := (disk_continuous inner_pos (inner f)).comp (diskSource_continuous 0 r)
  have e := fourierCoeff.add
    (h₁.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (h₂.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  refine (congrFun e n).trans ?_
  simp only [Pi.add_apply, Function.comp_def]
  rw [grafCircle_diskSource n besselJ1_first_two.1 hr 0
      ((Lp.memLp (outer f)).integrable (by norm_num)),
    grafCircle_diskSource n inner_pos (inner_lt.le.trans hr) 0
      ((Lp.memLp (inner f)).integrable (by norm_num)),
    outer_coeff, inner_coeff, sourceRadius]
  split <;> ring

/-- Equality of the H¹ trace with the actual two-circle potential on the
boundary, including the singular self layer at equal radii. -/
theorem equiv_ae (f : LogCircleL2) :
    trace (equiv f) =ᵐ[logCircleMeasure] (fun u => layer f (diskSource 0 besselJ1First u)) := by
  have ht : MemLp (trace (equiv f)) 2 logCircleMeasure :=
    (memLp_const (equiv f).1).add (Lp.memLp (equiv f).2.val.1)
  have hu : MemLp (fun u => layer f (diskSource 0 besselJ1First u)) 2 logCircleMeasure :=
    ((layer_continuous f).comp (diskSource_continuous 0 besselJ1First)).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : ht.toLp _ = hu.toLp _ := by
    apply (@fourierBasis (2 * π) _).repr.injective
    apply lp.ext
    funext n
    rw [fourierBasis_repr, fourierBasis_repr, fourierCoeff_congr_ae ht.coeFn_toLp,
      fourierCoeff_congr_ae hu.coeFn_toLp, equiv_coeff]
    exact (layer_coeff f n le_rfl).symm
  refine ht.coeFn_toLp.symm.trans ?_
  rw [he]
  exact hu.coeFn_toLp

/-- A continuous representative of any assigned trace is attained pointwise. -/
theorem solve_boundary (q : Trace) {u : LogTheta → ℂ} (hu : Continuous u)
    (hq : trace q =ᵐ[logCircleMeasure] u) :
    (fun t => layer (equiv.symm q) (diskSource 0 besselJ1First t)) = u := by
  have h := equiv_ae (equiv.symm q)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  exact Measure.eq_of_ae_eq (μ := logCircleMeasure) (h.symm.trans hq)
    ((layer_continuous _).comp (diskSource_continuous _ _)) hu

/-- The outgoing transfer from a prescribed H¹ trace to any outer circle.
The auxiliary radius cancels, including on modes ±1. -/
theorem transfer_coeff (q : Trace) (n : ℤ) {r : ℝ} (hr : besselJ1First ≤ r) :
    fourierCoeff (fun t => layer (equiv.symm q) (diskSource 0 r t)) n =
      (Hankel.order n.natAbs r / Hankel.order n.natAbs besselJ1First) *
      fourierCoeff (trace q) n := by
  rw [layer_coeff _ _ hr, inv_coeff, ← mul_div_assoc, div_eq_iff (symbol_ne _), symbol]
  have h := Hankel.nicholsonFormula.ne_zero n.natAbs besselJ1_first_two.1
  field_simp

/-- The inverse solves the physical integral equation uniquely in the
space of densities with the specified split of Fourier modes. -/
theorem solve_iff (q : Trace) (f : LogCircleL2) :
    ((fun t => layer f (diskSource 0 besselJ1First t)) =ᵐ[logCircleMeasure] trace q) ↔
      f = equiv.symm q := by
  constructor
  · intro h
    apply equiv.injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    apply coordinates.injective
    apply lp.ext
    funext n
    rw [coordinates_apply, coordinates_apply, fourierCoeff_congr_ae ((equiv_ae f).trans h)]
  · rintro rfl
    have h := equiv_ae (equiv.symm q)
    rw [ContinuousLinearEquiv.apply_symm_apply] at h
    exact h.symm

theorem existsUnique_layer (q : Trace) :
    ∃! f : LogCircleL2, (fun t => layer f (diskSource 0 besselJ1First t))
      =ᵐ[logCircleMeasure] trace q :=
  ⟨equiv.symm q, (solve_iff q _).mpr rfl, fun f hf => (solve_iff q f).mp hf⟩

/-- The physical far field of the split source. -/
def pattern (f : LogCircleL2) : Field :=
  layerFar logCircleMeasure (diskSource 0 besselJ1First) (outer f) physicalGamma +
  layerFar logCircleMeasure (diskSource 0 (besselJ1First / 2)) (inner f) physicalGamma

private theorem disk_radiator {s : ℝ} (hs : 0 < s) (f : LogCircleL2) :
    Radiator 1 (Metric.ball 0 s)
      (layerField logCircleMeasure (diskSource 0 s) f physicalH0)
      (layerFar logCircleMeasure (diskSource 0 s) f physicalGamma) := by
  have hγ : physicalGamma = Hankel.prefactor * (Real.sqrt π : ℂ) := by
    simpa only [Hankel.farCoeff, pow_zero, one_mul] using
      (Hankel.farCoeff_physical 0).symm
  rw [hγ, ← Hankel.order_zero_physical]
  exact const_raw_disk_radiator Hankel.prefactor 0 hs (Lp.memLp f)

/-- The layer solves the exterior Helmholtz equation, is continuous up to
the boundary and has the Sommerfeld condition and the specified far field. -/
theorem layer_radiator (f : LogCircleL2) :
    Radiator 1 (Metric.ball 0 besselJ1First) (layer f) (pattern f) := by
  have h := (disk_radiator besselJ1_first_two.1 (outer f)).add
    (disk_radiator inner_pos (inner f)) Metric.isBounded_ball Metric.isBounded_ball
  rw [Set.union_eq_self_of_subset_right (Metric.ball_subset_ball inner_lt.le)] at h
  exact h

/-- Each trace has a continuous representative obtained from its unique
source. This representative is the boundary restriction of a radiator. -/
theorem realization (q : Trace) :
    Radiator 1 (Metric.ball 0 besselJ1First)
      (layer (equiv.symm q)) (pattern (equiv.symm q)) ∧
    trace q =ᵐ[logCircleMeasure]
      (fun t => layer (equiv.symm q) (diskSource 0 besselJ1First t)) :=
  ⟨layer_radiator _, ((solve_iff q _).mpr rfl).symm⟩

end FPW.WallDiagonal
