import FPW.CenterSampling
import FPW.FeedbackAssembly
import FPW.Geometry

/-!
# Returning two central layers to the finite array

The moving wall and a fixed auxiliary circle share the same physical Hankel kernel.
Their complex densities are real-linear in the local incident field. The normalization by
the square root of the number of disks is undone before evaluating the physical trace.
-/

noncomputable section
namespace FPW

open HankelArray CircleSelf MeasureTheory Set Filter
open scoped Real NNReal Topology

local instance : Fact (0 < (2 : ℝ) * π) := ⟨by positivity⟩

variable {E V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def centerTwoLayers (y b : LogTheta → ℂ) (p q : LogCircleL2) : Field :=
  layerField logCircleMeasure y p physicalH0 + layerField logCircleMeasure b q physicalH0

/-- The field is only needed at admissible shapes and sufficiently large array radii.
The zero extension off that set provides a map on the whole parameter space. -/
def centerReturn (M : ℝ) (N : ℕ) (L : ℝ) (y : E → LogTheta → ℂ) (b : LogTheta → ℂ)
    (T U : E → V →L[ℝ] LogCircleL2) (g : E) : V →L[ℝ] Traces N := by
  classical
  exact if h : CenterGap M N L ∧ CenterSource (y g) L ∧ CenterSource b L then
    (Real.sqrt (N : ℝ))⁻¹ • (h.1.realResponse h.2.1 (T g) + h.1.realResponse h.2.2 (U g))
  else 0

variable {M L : ℝ} {N : ℕ} {y : E → LogTheta → ℂ} {b : LogTheta → ℂ}
  {T U : E → V →L[ℝ] LogCircleL2} {g : E}

theorem HankelArray.CenterGap.pos (h : CenterGap M N L) : 0 < N := by
  by_contra! he
  have heq : N = 0 := Nat.eq_zero_of_le_zero he
  have hpos := h.one
  norm_num [heq, ringRadius] at hpos

theorem centerReturn_eq (h : CenterGap M N L) (hy : CenterSource (y g) L)
    (hb : CenterSource b L) (T U : E → V →L[ℝ] LogCircleL2) :
    centerReturn M N L y b T U g = (Real.sqrt (N:ℝ))⁻¹ •
      (h.realResponse hy (T g) + h.realResponse hb (U g)) := by
  classical
  rw [centerReturn, dif_pos ⟨h, hy, hb⟩]

private theorem center_norm_smul (r : ℝ) (A : V →L[ℝ] Traces N) :
    ‖r • A‖ ≤ ‖r‖ * ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [smul_apply, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (A.le_opNorm v) (norm_nonneg _)

private theorem center_smul_sub (r : ℝ) (A B : V →L[ℝ] Traces N) :
    r • A - r • B = r • (A - B) := by
  ext1 v
  rw [sub_apply, smul_apply, smul_apply, smul_apply, sub_apply, smul_sub]

private theorem center_complex_scaling {r : ℝ} (hr : r ≠ 0) (x : Traces N) :
    (r:ℂ) • r⁻¹ • x = x := by
  have he : (r:ℂ) • (r⁻¹ • x) = r • (r⁻¹ • x) := IsScalarTower.algebraMap_smul ℂ r _
  exact he.trans (smul_inv_smul₀ hr _)

theorem centerReturn_mul (h : CenterGap M N L) (hy : CenterSource (y g) L)
    (hb : CenterSource b L) (T U : E → V →L[ℝ] LogCircleL2) (v : V) :
    (Real.sqrt (N:ℝ) : ℂ) • centerReturn M N L y b T U g v =
      h.realResponse hy (T g) v + h.realResponse hb (U g) v := by
  have hN := h.pos
  have hs : 0 < Real.sqrt (N:ℝ) := by positivity
  rw [centerReturn_eq h hy hb, smul_apply, add_apply, center_complex_scaling hs.ne']

theorem centerReturn_trace (h : CenterGap M N L) (hy : CenterSource (y g) L)
    (hb : CenterSource b L) (T U : E → V →L[ℝ] LogCircleL2) (v : V) (j : Fin N) :
    trace (((Real.sqrt (N:ℝ) : ℂ) • centerReturn M N L y b T U g v) j) =ᵐ[logCircleMeasure]
      fun t => centerTwoLayers (y g) b (T g v) (U g v) (samplePoint M j t) := by
  rw [centerReturn_mul h hy hb]
  filter_upwards [CrossDisk.trace_add_ae (h.realResponse hy (T g) v j)
    (h.realResponse hb (U g) v j), h.realResponse_ae hy (T g) v j, h.realResponse_ae hb (U g) v j]
    with t hsum ht hu
  exact hsum.trans (congrArg₂ (· + ·) ht hu)

theorem centerTwoLayers_continuous (h : CenterGap M N L) {z : LogTheta → ℂ}
    (hy : CenterSource z L) (hb : CenterSource b L)
    (p q : LogCircleL2) (j : Fin N) :
    Continuous (centerTwoLayers z b p q ∘ samplePoint M j) :=
  ((h.l2_sample hy p).sample_cont j).add ((h.l2_sample hb q).sample_cont j)

private theorem centerSampleNorm_circle (h : CenterGap M N L) :
    centerSampleNorm logCircleMeasure N = 3 * Real.sqrt 10 * ‖physicalGamma‖ := by
  rw [centerSampleNorm_eq _ h.pos, probReal_univ, Real.sqrt_one, mul_one]

/-- A common upper bound for the size and the Lipschitz constant before dividing by √N.
A controls movement of the first source, B both density variations, W both density norms. -/
def centerReturnConst (A B W : ℝ≥0) : ℝ≥0 :=
  ⟨3 * Real.sqrt 10 * ‖physicalGamma‖ *
    (2 * (W:ℝ) + 2 * (B:ℝ) + 3 * (A:ℝ) * (W:ℝ)), by positivity⟩

theorem centerReturn_norm (h : CenterGap M N L) (hy : CenterSource (y g) L)
    (hb : CenterSource b L) (A B W : ℝ≥0)
    (ht : ‖T g‖ ≤ (W:ℝ)) (hu : ‖U g‖ ≤ (W:ℝ)) :
    ‖centerReturn M N L y b T U g‖ ≤ (feedbackRate (centerReturnConst A B W) N : ℝ) := by
  rw [centerReturn_eq h hy hb]
  apply le_trans (center_norm_smul _ _)
  rw [Real.norm_of_nonneg (by positivity)]
  let C := centerSampleNorm logCircleMeasure N
  have hc : 0 ≤ C := centerSampleNorm_nonneg _ _
  have he : (feedbackRate (centerReturnConst A B W) N : ℝ) =
      (Real.sqrt (N:ℝ))⁻¹ * (C * (2 * (W:ℝ) + 2 * (B:ℝ) + 3 * (A:ℝ) * (W:ℝ))) := by
    unfold C
    rw [centerSampleNorm_circle h]
    exact div_eq_inv_mul _ _
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_add_le (h.realResponse hy (T g)) (h.realResponse hb (U g))).trans ?_
  refine (add_le_add (h.realResponse_norm hy (T g)) (h.realResponse_norm hb (U g))).trans ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by
    linarith only [ht, hu, show 0 ≤ 2 * (B:ℝ) + 3 * (A:ℝ) * (W:ℝ) by positivity]) hc

section Parameter
variable [PseudoMetricSpace E] {D : Set E} {A B W : ℝ≥0}

structure CenterReturnData (D : Set E) (L : ℝ) (y : E → LogTheta → ℂ) (b : LogTheta → ℂ)
    (T U : E → V →L[ℝ] LogCircleL2) (A B W : ℝ≥0) : Prop where
  moving : ∀ g ∈ D, CenterSource (y g) L
  fixed : CenterSource b L
  displacement : ∀ g ∈ D, ∀ g' ∈ D, ∀ᵐ t ∂logCircleMeasure,
    ‖y g t - y g' t‖ ≤ (A:ℝ) * dist g g'
  first : ∀ g ∈ D, ‖T g‖ ≤ (W:ℝ)
  second : ∀ g ∈ D, ‖U g‖ ≤ (W:ℝ)
  first_lip : LipschitzOnWith B T D
  second_lip : LipschitzOnWith B U D

theorem centerReturn_bounds (h : CenterGap M N L) (d : CenterReturnData D L y b T U A B W) :
    (∀ g ∈ D, ‖centerReturn M N L y b T U g‖ ≤ (feedbackRate (centerReturnConst A B W) N : ℝ)) ∧
    LipschitzOnWith (feedbackRate (centerReturnConst A B W) N) (centerReturn M N L y b T U) D := by
  refine ⟨fun g hg => centerReturn_norm h (d.moving g hg) d.fixed A B W
    (d.first g hg) (d.second g hg), ?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro g hg g' hg'
  have hg₁ := d.moving g hg
  have hg₂ := d.moving g' hg'
  have ht := d.first_lip.dist_le_mul g hg g' hg'
  have hu := d.second_lip.dist_le_mul g hg g' hg'
  rw [dist_eq_norm] at ht hu
  have hmove := h.realResponse_lip hg₁ hg₂ (T g) (T g') dist_nonneg A.coe_nonneg
    (d.displacement g hg g' hg') ht (d.first g' hg')
  have hfix := h.realResponse_lip d.fixed d.fixed (U g) (U g') dist_nonneg
    (show (0:ℝ) ≤ 0 from le_rfl) (Eventually.of_forall fun t => by simp) hu (d.second g' hg')
  have hcomb (p q r s : V →L[ℝ] Traces N) :
      p+q-(r+s) = (p-r)+(q-s) := by
    ext1 v
    simp only [sub_apply, add_apply]
    abel
  rw [dist_eq_norm, centerReturn_eq h hg₁ d.fixed, centerReturn_eq h hg₂ d.fixed,
    center_smul_sub, hcomb]
  apply le_trans (center_norm_smul _ _)
  rw [Real.norm_of_nonneg (by positivity)]
  let C := centerSampleNorm logCircleMeasure N
  let Z := 2 * (W:ℝ) + 2 * (B:ℝ) + 3 * (A:ℝ) * (W:ℝ)
  have he : (feedbackRate (centerReturnConst A B W) N : ℝ) = (Real.sqrt (N:ℝ))⁻¹ * (C * Z) := by
    unfold C
    rw [centerSampleNorm_circle h]
    exact div_eq_inv_mul _ _
  rw [he, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_add_le (h.realResponse hg₁ (T g) - h.realResponse hg₂ (T g'))
    (h.realResponse d.fixed (U g) - h.realResponse d.fixed (U g'))).trans ?_
  refine (add_le_add hmove hfix).trans ?_
  rw [← add_mul, ← mul_add]
  apply mul_le_mul_of_nonneg_right _ dist_nonneg
  apply mul_le_mul_of_nonneg_left _ (centerSampleNorm_nonneg _ _)
  unfold Z
  linarith only [W.coe_nonneg]

end Parameter

/-- Upgrade angular equality to the pointwise trace on the whole physical array.
No separation between the individual disks is needed for this step. -/
theorem centerReturn_eqOn (h : CenterGap M N L) (hy : CenterSource (y g) L)
    (hb : CenterSource b L) (T U : E → V →L[ℝ] LogCircleL2) (v : V)
    (B : Traces N → Field) (hc : ∀ p, Continuous (B p))
    (ha : ∀ p, ∀ j : Fin N, (fun t => B p (samplePoint M j t)) =ᵐ[logCircleMeasure]
      trace (((Real.sqrt (N:ℝ) : ℂ) • p) j)) :
    EqOn (B (centerReturn M N L y b T U g v)) (centerTwoLayers (y g) b (T g v) (U g v))
      (frontier (microArray M N)) := by
  intro x hx
  have hcl := hx.1
  rw [microArray, closure_iUnion_of_finite, mem_iUnion] at hcl
  obtain ⟨j, hj⟩ := hcl
  have hfront : x ∈ frontier (Metric.ball (ringCenter j) (microRadius M j)) :=
    ⟨hj, fun hx' => hx.2 (interior_mono (subset_iUnion (fun i : Fin N => Metric.ball (ringCenter i) (microRadius M i)) j) hx')⟩
  rw [← diskSource_range _ (microRadius_pos M j)] at hfront
  obtain ⟨t, rfl⟩ := hfront
  have he := (ha (centerReturn M N L y b T U g v) j).trans (centerReturn_trace h hy hb T U v j)
  have hf := (hc (centerReturn M N L y b T U g v)).comp (CrossDisk.point_cont M j)
  exact congrFun (Measure.eq_of_ae_eq he hf
    (centerTwoLayers_continuous h hy hb (T g v) (U g v) j)) t

/-- Auxiliary source on the fixed half-radius circle. -/
theorem centerAuxSource {a L : ℝ} (ha : 0 < a) (hL : a / 2 ≤ L) :
    CenterSource (diskSource 0 (a/2)) L := by
  refine ⟨(diskSource_continuous _ _).measurable, fun t => ?_⟩
  rw [diskSource, zero_add, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    show ‖fourier 1 t‖ = 1 from Circle.norm_coe _, mul_one]
  exact hL

/-- The two auxiliary modes are encoded in the same L² measure as the moving source. -/
def centerUnitMode (n : ℤ) : ℂ →L[ℝ] LogCircleL2 :=
  ((ContinuousLinearMap.id ℂ ℂ).smulRight
    (fourierLp 2 n : LogCircleL2)).restrictScalars ℝ

theorem centerUnitMode_apply (n : ℤ) (z : ℂ) :
    centerUnitMode n z = z • (fourierLp 2 n : LogCircleL2) := rfl

theorem centerUnitMode_norm (n : ℤ) : ‖centerUnitMode n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  have h : ‖(fourierLp 2 n : LogCircleL2)‖ = 1 :=
    (orthonormal_fourier (T := 2 * π)).norm_eq_one n
  rw [centerUnitMode_apply, norm_smul, h, mul_one, one_mul]

theorem centerUnitMode_ae (n : ℤ) (z : ℂ) :
    (centerUnitMode n z : LogTheta → ℂ) =ᵐ[logCircleMeasure] fun t => z * fourier n t := by
  rw [centerUnitMode_apply]
  filter_upwards [Lp.coeFn_smul z (fourierLp 2 n : LogCircleL2),
    coeFn_fourierLp (T := 2 * π) 2 n] with t ht hf
  rw [ht, Pi.smul_apply, smul_eq_mul, hf]

def centerFirstDensity (P Q : V →L[ℝ] ℂ) : V →L[ℝ] LogCircleL2 :=
  (centerUnitMode 1).comp P + (centerUnitMode (-1)).comp Q

theorem centerFirstDensity_ae (P Q : V →L[ℝ] ℂ) (v : V) :
    (centerFirstDensity P Q v : LogTheta → ℂ) =ᵐ[logCircleMeasure]
      fun t => P v * fourier 1 t + Q v * fourier (-1) t := by
  change (↑(centerUnitMode 1 (P v) + centerUnitMode (-1) (Q v)) : LogTheta → ℂ) =ᵐ[_] _
  filter_upwards [Lp.coeFn_add (centerUnitMode 1 (P v)) (centerUnitMode (-1) (Q v)),
    centerUnitMode_ae 1 (P v), centerUnitMode_ae (-1) (Q v)] with t ht hp hq
  rw [ht, Pi.add_apply, hp, hq]

theorem centerFirstDensity_norm (P Q : V →L[ℝ] ℂ) :
    ‖centerFirstDensity P Q‖ ≤ ‖P‖ + ‖Q‖ := by
  have hd (n : ℤ) (S : V →L[ℝ] ℂ) : ‖(centerUnitMode n).comp S‖ ≤ ‖S‖ :=
    ((centerUnitMode n).opNorm_comp_le S).trans
      (mul_le_of_le_one_left (norm_nonneg _) (centerUnitMode_norm n))
  exact (norm_add_le ((centerUnitMode 1).comp P) ((centerUnitMode (-1)).comp Q)).trans
    (add_le_add (hd _ _) (hd _ _))

theorem centerFirstDensity_sub_norm (P Q P' Q' : V →L[ℝ] ℂ) :
    ‖centerFirstDensity P Q - centerFirstDensity P' Q'‖ ≤ ‖P-P'‖ + ‖Q-Q'‖ := by
  have he : centerFirstDensity P Q - centerFirstDensity P' Q' =
      centerFirstDensity (P-P') (Q-Q') := by
    ext1 v
    simp only [centerFirstDensity, add_apply, sub_apply, ContinuousLinearMap.comp_apply, map_sub]
    abel
  rw [he]
  exact centerFirstDensity_norm _ _

/-- Literal integral formula for the two auxiliary modes, independent of the L²
representative chosen when the density is formed. -/
theorem centerFirstDensity_integral (a : ℝ) (P Q : V →L[ℝ] ℂ) (v : V) (x : ℂ) :
    layerField logCircleMeasure (diskSource 0 (a/2)) (centerFirstDensity P Q v) physicalH0 x =
      ∫ t, (P v * fourier 1 t + Q v * fourier (-1) t) *
        physicalH0 ‖x - diskSource 0 (a/2) t‖ ∂logCircleMeasure := by
  apply integral_congr_ae
  filter_upwards [centerFirstDensity_ae P Q v] with t ht
  rw [ht]

theorem CenterReturnData.of_first_modes [PseudoMetricSpace E] {D : Set E}
    {a : ℝ} (ha : 0 < a) (hL : a/2 ≤ L) {A B W : ℝ≥0} {P Q : E → V →L[ℝ] ℂ}
    (hmoving : ∀ g ∈ D, CenterSource (y g) L)
    (hmove : ∀ g ∈ D, ∀ g' ∈ D, ∀ᵐ t ∂logCircleMeasure,
      ‖y g t - y g' t‖ ≤ (A:ℝ) * dist g g')
    (hT : ∀ g ∈ D, ‖T g‖ ≤ (W:ℝ))
    (hPQ : ∀ g ∈ D, ‖P g‖ + ‖Q g‖ ≤ (W:ℝ))
    (hTl : LipschitzOnWith B T D)
    (hPQl : ∀ g ∈ D, ∀ g' ∈ D, ‖P g - P g'‖ + ‖Q g - Q g'‖ ≤ (B:ℝ) * dist g g') :
    CenterReturnData D L y (diskSource 0 (a/2)) T
      (fun g => centerFirstDensity (P g) (Q g)) A B W := by
  refine ⟨hmoving, centerAuxSource ha hL, hmove, hT,
    fun g hg => (centerFirstDensity_norm _ _).trans (hPQ g hg), hTl, ?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro g hg g' hg'
  rw [dist_eq_norm]
  exact (centerFirstDensity_sub_norm (P g) (Q g) (P g') (Q g')).trans (hPQl g hg g' hg')

end FPW
