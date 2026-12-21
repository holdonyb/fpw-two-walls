import FPW.BoundarySampling

/-!
# Far sampling of the true outgoing single layer

All sources lie in a fixed central closed ball. Away from twice that radius plus two,
the physical outgoing kernel and its first two radial derivatives are controlled on the
same scale. This gives bounds for both density changes and source-position changes.
-/

noncomputable section
namespace FPW

open Set MeasureTheory Filter Topology
open scoped Real RealInnerProductSpace ENNReal

theorem physicalH0_radialData : RadialData physicalH0 physicalGamma :=
  hankel0_radialData.const_mul hankelLogFactor

theorem physicalH0_disk_continuous (c : ℂ) {a : ℝ} (ha : 0 < a) {ρ : LogTheta → ℂ}
    (hρ : MemLp ρ 2 logCircleMeasure) :
    Continuous (layerField logCircleMeasure (diskSource c a) ρ physicalH0) := by
  have he : physicalH0 = fun r => ((1 - Complex.I) / (π : ℂ)) * Hankel.raw r :=
    funext physicalH0_eq_raw
  rw [he]
  exact const_raw_disk_continuous _ _ ha hρ

theorem physicalH0_disk_radiator (c : ℂ) {a : ℝ} (ha : 0 < a) {ρ : LogTheta → ℂ}
    (hρ : MemLp ρ 2 logCircleMeasure) :
    Radiator 1 (Metric.ball c a)
      (layerField logCircleMeasure (diskSource c a) ρ physicalH0)
      (layerFar logCircleMeasure (diskSource c a) ρ physicalGamma) :=
  (diskSource_layer c a hρ).radiator_of_continuousOn physicalH0_radialData
    (diskSource_range_subset c ha) (physicalH0_disk_continuous c ha hρ).continuousOn

theorem physicalH0_disk_radiator_sum {ι : Type*} [Fintype ι] (c : ι → ℂ) {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) {ρ : ι → LogTheta → ℂ} (hρ : ∀ i, MemLp (ρ i) 2 logCircleMeasure) :
    Radiator 1 (⋃ i, Metric.ball (c i) (a i))
      (fun x => ∑ i, layerField logCircleMeasure (diskSource (c i) (a i)) (ρ i) physicalH0 x)
      (fun e => ∑ i, layerFar logCircleMeasure (diskSource (c i) (a i)) (ρ i) physicalGamma e) :=
  disk_radiator_sum fun i => physicalH0_disk_radiator (c i) (ha i) (hρ i)

namespace HankelArray

open CircleSelf

def centerDecay (R : ℝ) : ℝ := 3 * ‖physicalGamma‖ / Real.sqrt R

theorem centerDecay_nonneg (R : ℝ) : 0 ≤ centerDecay R := by
  unfold centerDecay
  positivity

variable {R r s : ℝ}

private theorem kernel_far_bounds (hR : 1 ≤ R) (hr : R ≤ r) :
    ‖physicalH0 r‖ ≤ centerDecay R ∧ ‖physicalH0D r‖ ≤ centerDecay R ∧
      ‖physicalH0DD r‖ ≤ centerDecay R := by
  have hRp := zero_lt_one.trans_le hR
  have hrp := hRp.trans_le hr
  let G := ‖physicalGamma‖ / Real.sqrt R
  have hG : 0 ≤ G := by unfold G; positivity
  have h₀ : ‖physicalH0 r‖ ≤ G :=
    (physicalH0_bound hrp).trans (div_le_div_of_nonneg_left (norm_nonneg _)
      (Real.sqrt_pos.2 hRp) (Real.sqrt_le_sqrt hr))
  have h₁ : ‖physicalH0D r‖ ≤ 2 * G := by
    refine (norm_le_norm_sub_add _ (Complex.I * physicalH0 r)).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, two_mul]
    refine add_le_add ((physicalH0_radiation hrp).trans ?_) h₀
    refine div_le_div_of_nonneg_left (norm_nonneg _) (Real.sqrt_pos.2 hRp) ?_
    refine (Real.sqrt_le_sqrt hr).trans ?_
    exact le_mul_of_one_le_left (Real.sqrt_nonneg _) (by linarith)
  have h₂ : ‖physicalH0DD r‖ ≤ 3 * G := by
    have he : physicalH0DD r = -(physicalH0D r / (r : ℂ) + physicalH0 r) := by
      have hn := Complex.ofReal_ne_zero.mpr hrp.ne'
      field_simp
      linear_combination physicalH0_ode hrp
    rw [he, norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hrp.le]
    linarith [div_le_self (norm_nonneg (physicalH0D r)) (hR.trans hr)]
  rw [show centerDecay R = 3 * G by unfold centerDecay G; ring]
  exact ⟨by linarith, by linarith, h₂⟩

private theorem kernel_far_lip (hR : 1 ≤ R) (hr : R ≤ r) (hs : R ≤ s) :
    ‖physicalH0 r - physicalH0 s‖ ≤ centerDecay R * |r-s| ∧
      ‖physicalH0D r - physicalH0D s‖ ≤ centerDecay R * |r-s| := by
  have hp (x : ℝ) (hx : x ∈ Ici R) : 0 < x := (zero_lt_one.trans_le hR).trans_le hx
  rw [← Real.norm_eq_abs]
  constructor
  · refine (convex_Ici (𝕜 := ℝ) R).norm_image_sub_le_of_norm_deriv_le
      (fun x hx => (hasDerivAt_physicalH0 (hp x hx)).differentiableAt) ?_ hs hr
    intro x hx
    rw [(hasDerivAt_physicalH0 (hp x hx)).deriv]
    exact (kernel_far_bounds hR hx).2.1
  · refine (convex_Ici (𝕜 := ℝ) R).norm_image_sub_le_of_norm_deriv_le
      (fun x hx => (hasDerivAt_physicalH0D (hp x hx)).differentiableAt) ?_ hs hr
    intro x hx
    rw [(hasDerivAt_physicalH0D (hp x hx)).deriv]
    exact (kernel_far_bounds hR hx).2.2

private def projUnit (e z : ℂ) := ⟪e,z⟫ / ‖z‖

private theorem projUnit_bound {z : ℂ} (hz : 0 < ‖z‖) (e : ℂ) :
    |projUnit e z| ≤ ‖e‖ := by
  rw [projUnit, abs_div, abs_of_pos hz, div_le_iff₀ hz]
  exact (Real.norm_eq_abs _).symm.le.trans (norm_inner_le_norm (𝕜 := ℝ) e z)

private theorem projUnit_lip {z w : ℂ} (hz : 1 ≤ ‖z‖) (hw : 1 ≤ ‖w‖) (e : ℂ) :
    |projUnit e z - projUnit e w| ≤ 2 * ‖e‖ * ‖z - w‖ := by
  have hw' := zero_lt_one.trans_le hw
  have hz' := zero_lt_one.trans_le hz
  have he : (projUnit e z - projUnit e w) * ‖z‖ =
      ⟪e,z - w⟫ + projUnit e w * (‖w‖ - ‖z‖) := by
    rw [projUnit, projUnit, inner_sub_right]
    field_simp
    ring
  refine (le_mul_of_one_le_right (abs_nonneg _) hz).trans ?_
  rw [← abs_of_pos hz', ← abs_mul, he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_sub_comm ‖w‖ ‖z‖, mul_assoc, two_mul]
  exact add_le_add ((Real.norm_eq_abs _).symm.le.trans (norm_inner_le_norm (𝕜 := ℝ) e (z-w)))
    (mul_le_mul (projUnit_bound hw' e) (abs_norm_sub_norm_le z w)
      (abs_nonneg _) (norm_nonneg _))

private theorem kernel_deriv {z : ℂ} (hz : 0 < ‖z‖) (e : ℂ) :
    fderiv ℝ (radialKernel physicalH0) z e = physicalH0D ‖z‖ * (projUnit e z : ℂ) := by
  rw [physicalH0_radialData.kernel_fderiv (norm_pos_iff.mp hz),
    (hasDerivAt_physicalH0 hz).deriv, projUnit]

private theorem kernel_deriv_bound (hR : 1 ≤ R) {z : ℂ} (hz : R ≤ ‖z‖) (e : ℂ) :
    ‖fderiv ℝ (radialKernel physicalH0) z e‖ ≤ centerDecay R * ‖e‖ := by
  have hp := (zero_lt_one.trans_le hR).trans_le hz
  rw [kernel_deriv hp, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul (kernel_far_bounds hR hz).2.1 (projUnit_bound hp e)
    (abs_nonneg _) (centerDecay_nonneg R)

private theorem kernel_deriv_lip (hR : 1 ≤ R) {z w : ℂ} (hz : R ≤ ‖z‖) (hw : R ≤ ‖w‖)
    (e : ℂ) : ‖fderiv ℝ (radialKernel physicalH0) z e -
      fderiv ℝ (radialKernel physicalH0) w e‖ ≤ 3 * centerDecay R * ‖z - w‖ * ‖e‖ := by
  have hp := (zero_lt_one.trans_le hR).trans_le hz
  have hq := (zero_lt_one.trans_le hR).trans_le hw
  rw [kernel_deriv hp, kernel_deriv hq]
  have hl := (kernel_far_lip hR hz hw).2.trans
    (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le z w) (centerDecay_nonneg _))
  have he (a b c d : ℂ) : a*b-c*d = (a-c)*b + c*(b-d) := by ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  refine (add_le_add
    (mul_le_mul hl (projUnit_bound hp e) (abs_nonneg _) (by have := centerDecay_nonneg R; positivity))
    (mul_le_mul (kernel_far_bounds hR hw).2.1 (projUnit_lip (hR.trans hz) (hR.trans hw) e)
      (abs_nonneg _) (centerDecay_nonneg R))).trans ?_
  exact le_of_eq (by ring)

/-- A fixed central ball, far enough from every sampled disk. -/
structure CenterGap (M : ℝ) (N : ℕ) (L : ℝ) : Prop where
  hM : 0 < M
  hL : 0 ≤ L
  far : 2 * (L + 1) ≤ ringRadius N

/-- A center layer sampled with its original parameter measure. -/
structure CenterSource {α : Type*} [MeasurableSpace α] (y : α → ℂ) (L : ℝ) : Prop where
  meas : Measurable y
  bound : ∀ t, ‖y t‖ ≤ L

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {y w ρ : α → ℂ}
  {L M : ℝ} {N : ℕ}

def centerScale (N : ℕ) := centerDecay (ringRadius N / 2)

theorem centerScale_nonneg (N : ℕ) : 0 ≤ centerScale N := centerDecay_nonneg _

theorem centerScale_eq (N : ℕ) :
    centerScale N = 3 * Real.sqrt 10 * ‖physicalGamma‖ / Real.sqrt (N:ℝ) := by
  unfold centerScale centerDecay ringRadius
  rw [show (N:ℝ) / 5 / 2 = N / 10 by ring, Real.sqrt_div (by positivity), div_div_eq_mul_div]
  ring

theorem eventually_centerGap (hM : 0 < M) (hL : 0 ≤ L) :
    ∀ᶠ N : ℕ in atTop, CenterGap M N L := by
  filter_upwards [ringRadius_tendsto_atTop.eventually (eventually_ge_atTop (2 * (L+1)))]
    with N hN using ⟨hM, hL, hN⟩

theorem CenterGap.one (h : CenterGap M N L) : 1 ≤ ringRadius N / 2 := by
  linarith [h.far, h.hL]

theorem CenterGap.lower (h : CenterGap M N L) (j : Fin N) {x : ℂ}
    (hx : x ∈ microClosedDisk M j) : ringRadius N / 2 + L ≤ ‖x‖ := by
  have hr : microRadius M j ≤ 1 := by
    have hM := h.hM
    refine (microRadius_le_envelope hM j).trans ?_
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  rw [microClosedDisk, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hx
  have ht := norm_sub_norm_le (ringCenter j) x
  rw [norm_ringCenter] at ht
  linarith only [h.far, hx, ht, hr]

theorem CenterGap.sep (h : CenterGap M N L) (hy : CenterSource y L) (j : Fin N) {x : ℂ}
    (hx : x ∈ microClosedDisk M j) (t : α) : ringRadius N / 2 ≤ ‖x - y t‖ := by
  exact le_trans (by linarith [hy.bound t, h.lower j hx]) (norm_sub_norm_le x (y t))

theorem CenterSource.support (hy : CenterSource y L) :
    range y ⊆ Metric.closedBall 0 L := by
  rintro _ ⟨t, rfl⟩
  simpa [Metric.mem_closedBall] using hy.bound t

theorem CenterGap.exterior_mem (h : CenterGap M N L) (hy : CenterSource y L) (j : Fin N)
    {x : ℂ} (hx : x ∈ microClosedDisk M j) : x ∈ exterior (range y) := by
  intro ht
  have hm := closure_minimal hy.support Metric.isClosed_closedBall ht
  rw [Metric.mem_closedBall, dist_zero_right] at hm
  linarith only [h.lower j hx, h.one, hm]

theorem CenterSource.src (hy : CenterSource y L) (hρ : Integrable ρ μ) :
    LayerSource μ y ρ :=
  ⟨hy.meas, Metric.isBounded_closedBall.subset hy.support, hρ⟩

theorem CenterGap.diff (h : CenterGap M N L) (hy : CenterSource y L) (hρ : Integrable ρ μ)
    (j : Fin N) {x : ℂ} (hx : x ∈ microClosedDisk M j) :
    DifferentiableAt ℝ (layerField μ y ρ physicalH0) x := by
  have hm := (exterior_open _).mem_nhds (h.exterior_mem hy j hx)
  exact (((hy.src hρ).helmholtz physicalH0_radialData).1.contDiffAt hm).differentiableAt
    (by norm_num)

theorem CenterGap.sample (h : CenterGap M N L) (hy : CenterSource y L)
    (hρ : Integrable ρ μ) :
    SampleBound M N (layerField μ y ρ physicalH0) (centerScale N * ∫ t, ‖ρ t‖ ∂μ) := by
  have hn : 0 ≤ ∫ t, ‖ρ t‖ ∂μ := integral_nonneg fun t => norm_nonneg _
  have hC := centerScale_nonneg N
  refine SampleBound.of_fderiv h.hM (mul_nonneg hC hn) ?_
    (fun j _ hx => h.diff hy hρ j hx) ?_
  · intro j x hx
    rw [mul_comm, ← integral_mul_const]
    apply norm_integral_le_of_norm_le (hρ.norm.mul_const (centerScale N))
    filter_upwards with t
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (kernel_far_bounds h.one (h.sep hy j hx t)).1
      (norm_nonneg _)
  · intro j x hx
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC hn)
    intro e
    rw [(hy.src hρ).fderiv_apply physicalH0_radialData (h.exterior_mem hy j hx),
      mul_comm (centerScale N), mul_assoc, ← integral_mul_const]
    apply norm_integral_le_of_norm_le (hρ.norm.mul_const (centerScale N * ‖e‖))
    filter_upwards with t
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (kernel_deriv_bound h.one (h.sep hy j hx t) e)
      (norm_nonneg _)

/-- Displacing the whole central parametrisation changes the sample by the same order
as the displacement, including its angular Sobolev component. -/
theorem CenterGap.sample_sub (h : CenterGap M N L) (hy : CenterSource y L)
    (hw : CenterSource w L) (hρ : Integrable ρ μ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hmove : ∀ᵐ t ∂μ, ‖y t - w t‖ ≤ δ) :
    SampleBound M N (layerField μ y ρ physicalH0 - layerField μ w ρ physicalH0)
      (3 * centerScale N * δ * ∫ t, ‖ρ t‖ ∂μ) := by
  have hn : 0 ≤ ∫ t, ‖ρ t‖ ∂μ := integral_nonneg fun t => norm_nonneg _
  have hC := centerScale_nonneg N
  have hb : 0 ≤ 3 * centerScale N * δ * ∫ t, ‖ρ t‖ ∂μ := by positivity
  have hh (x : ℂ) (t : α) (ht : ‖y t - w t‖ ≤ δ) :
      ‖(x - y t) - (x - w t)‖ ≤ δ := by
    rwa [sub_sub_sub_cancel_left, norm_sub_rev]
  have sy := hy.src hρ
  have sw := hw.src hρ
  refine SampleBound.of_fderiv h.hM hb ?_
    (fun j _ hx => (h.diff hy hρ j hx).sub (h.diff hw hρ j hx)) ?_
  · intro j x hx
    have iy := sy.wave_integrable physicalH0_radialData (h.exterior_mem hy j hx)
    have iw := sw.wave_integrable physicalH0_radialData (h.exterior_mem hw j hx)
    rw [Pi.sub_apply, layerField, layerField, ← integral_sub iy iw, mul_comm,
      ← integral_mul_const]
    apply norm_integral_le_of_norm_le (hρ.norm.mul_const _)
    filter_upwards [hmove] with t ht
    rw [← mul_sub, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (kernel_far_lip h.one (h.sep hy j hx t) (h.sep hw j hx t)).1.trans ?_
    exact mul_le_mul (show centerScale N ≤ 3 * centerScale N by linarith)
      ((abs_norm_sub_norm_le _ _).trans (hh x t ht)) (abs_nonneg _) (by positivity)
  · intro j x hx
    apply ContinuousLinearMap.opNorm_le_bound _ hb
    intro e
    have hyx := h.exterior_mem hy j hx
    have hwx := h.exterior_mem hw j hx
    have iy := sy.derivative_integrable physicalH0_radialData hyx e
    have iw := sw.derivative_integrable physicalH0_radialData hwx e
    rw [fderiv_sub (h.diff hy hρ j hx) (h.diff hw hρ j hx), sub_apply,
      sy.fderiv_apply physicalH0_radialData hyx, sw.fderiv_apply physicalH0_radialData hwx,
      ← integral_sub iy iw, mul_comm (3 * centerScale N * δ), mul_assoc,
      ← integral_mul_const]
    apply norm_integral_le_of_norm_le (hρ.norm.mul_const _)
    filter_upwards [hmove] with t ht
    rw [← mul_sub, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (kernel_deriv_lip h.one (h.sep hy j hx t) (h.sep hw j hx t) e).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hh x t ht) (mul_nonneg (by norm_num) hC)) (norm_nonneg _)

section SquareDensity

variable (μ)

def centerSampleNorm (N : ℕ) := Real.sqrt (N:ℝ) * (centerScale N * Real.sqrt (μ.real univ))

theorem centerSampleNorm_nonneg (N : ℕ) : 0 ≤ centerSampleNorm μ N := by
  unfold centerSampleNorm
  have := centerScale_nonneg N
  positivity

theorem centerSampleNorm_eq (hN : 0 < N) :
    centerSampleNorm μ N = 3 * Real.sqrt 10 * ‖physicalGamma‖ * Real.sqrt (μ.real univ) := by
  have hs : 0 < Real.sqrt (N:ℝ) := by positivity
  rw [centerSampleNorm, centerScale_eq]
  field_simp

variable {μ} [IsFiniteMeasure μ]

theorem center_density_L1 (q : Lp ℂ 2 μ) :
    (∫ t, ‖q t‖ ∂μ) ≤ Real.sqrt (μ.real univ) * ‖q‖ := by
  have hu := Lp.memLp q
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (show (1 : ℝ≥0∞) ≤ 2 by norm_num) hu.aestronglyMeasurable
  rw [show 1 / (1:ℝ≥0∞).toReal - 1 / (2:ℝ≥0∞).toReal = (1/2:ℝ) by norm_num] at h
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top hu.eLpNorm_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ univ))) h
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at he
  rw [integral_norm_eq_lintegral_enorm hu.aestronglyMeasurable,
    ← eLpNorm_one_eq_lintegral_enorm, Real.sqrt_eq_rpow, measureReal_def, Lp.norm_def, mul_comm]
  exact he

theorem CenterGap.l2_sample (h : CenterGap M N L) (hy : CenterSource y L) (q : Lp ℂ 2 μ) :
    SampleBound M N (layerField μ y q physicalH0)
      (centerScale N * (Real.sqrt (μ.real univ) * ‖q‖)) :=
  (h.sample hy ((Lp.memLp q).integrable (by norm_num))).weaken
    (mul_le_mul_of_nonneg_left (center_density_L1 q) (centerScale_nonneg _))

def CenterGap.samplingLinear (h : CenterGap M N L) (hy : CenterSource y L) :
    Lp ℂ 2 μ →ₗ[ℂ] Traces N where
  toFun q := (h.l2_sample hy q).tr
  map_add' q r := by
    ext1 j
    apply CrossDisk.trace_ext_ae
    filter_upwards [(h.l2_sample hy (q+r)).tr_ae j, (h.l2_sample hy q).tr_ae j,
      (h.l2_sample hy r).tr_ae j, CrossDisk.trace_add_ae ((h.l2_sample hy q).tr j)
        ((h.l2_sample hy r).tr j)] with t hqr hq hr ha
    change trace ((h.l2_sample hy (q+r)).tr j) t =
      trace ((h.l2_sample hy q).tr j + (h.l2_sample hy r).tr j) t
    rw [hqr, ha, hq, hr]
    have hx := h.exterior_mem hy j (samplePoint_mem M j t)
    have hi (p : Lp ℂ 2 μ) := (hy.src ((Lp.memLp p).integrable (by norm_num))).wave_integrable
      physicalH0_radialData hx
    unfold layerField
    rw [← integral_add (hi q) (hi r)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add q r] with a ha'
    rw [ha', Pi.add_apply, add_mul]
  map_smul' z q := by
    ext1 j
    apply CrossDisk.trace_ext_ae
    filter_upwards [(h.l2_sample hy (z • q)).tr_ae j, (h.l2_sample hy q).tr_ae j,
      CrossDisk.trace_smul_ae z ((h.l2_sample hy q).tr j)] with t hzq hq ha
    change trace ((h.l2_sample hy (z • q)).tr j) t =
      trace (z • (h.l2_sample hy q).tr j) t
    rw [hzq, ha, hq]
    unfold layerField
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul z q] with a ha'
    rw [ha', Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- Sampling depends linearly on the source density. The operator acts on genuine L²
equivalence classes. Its values agree almost everywhere with the physical angular samples. -/
def CenterGap.sampling (h : CenterGap M N L) (hy : CenterSource y L) :
    Lp ℂ 2 μ →L[ℂ] Traces N :=
  (h.samplingLinear hy).mkContinuous (centerSampleNorm μ N) fun q => by
    rw [centerSampleNorm, mul_assoc, mul_assoc]
    exact (h.l2_sample hy q).tr_norm

theorem CenterGap.sampling_apply (h : CenterGap M N L) (hy : CenterSource y L) (q : Lp ℂ 2 μ) :
    h.sampling hy q = (h.l2_sample hy q).tr := rfl

theorem CenterGap.sampling_ae (h : CenterGap M N L) (hy : CenterSource y L)
    (q : Lp ℂ 2 μ) (j : Fin N) :
    trace (h.sampling hy q j) =ᵐ[logCircleMeasure]
      fun t => layerField μ y q physicalH0 (samplePoint M j t) :=
  (h.l2_sample hy q).tr_ae j

theorem CenterGap.sampling_norm (μ : Measure α) [IsFiniteMeasure μ] (h : CenterGap M N L)
    (hy : CenterSource y L) : ‖h.sampling (μ := μ) hy‖ ≤ centerSampleNorm μ N := by
  apply ContinuousLinearMap.opNorm_le_bound _ (centerSampleNorm_nonneg _ _)
  intro q
  rw [centerSampleNorm, mul_assoc, mul_assoc]
  exact (h.l2_sample hy q).tr_norm

theorem CenterGap.sampling_sub_norm (h : CenterGap M N L) (hy : CenterSource y L)
    (hw : CenterSource w L) {δ : ℝ} (hδ : 0 ≤ δ) (hmove : ∀ᵐ t ∂μ, ‖y t - w t‖ ≤ δ) :
    ‖h.sampling (μ := μ) hy - h.sampling (μ := μ) hw‖ ≤ 3 * centerSampleNorm μ N * δ := by
  have hn := centerSampleNorm_nonneg μ N
  have he := centerScale_nonneg N
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro q
  rw [sub_apply, h.sampling_apply hy, h.sampling_apply hw]
  have hb := h.sample_sub hy hw ((Lp.memLp q).integrable (by norm_num)) hδ hmove
  refine ((h.l2_sample hy q).tr_sub_norm (h.l2_sample hw q) hb).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (center_density_L1 q) (by positivity)) (Real.sqrt_nonneg _)).trans ?_
  unfold centerSampleNorm
  exact le_of_eq (by ring)

end SquareDensity

section ComposedResponse
variable [IsFiniteMeasure μ] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]


def CenterGap.realSampling (h : CenterGap M N L) (hy : CenterSource y L) :
    Lp ℂ 2 μ →L[ℝ] Traces N := (h.sampling hy).restrictScalars ℝ

theorem CenterGap.realSampling_norm (μ : Measure α) [IsFiniteMeasure μ]
    (h : CenterGap M N L) (hy : CenterSource y L) :
    ‖h.realSampling (μ := μ) hy‖ ≤ centerSampleNorm μ N := by
  rw [realSampling, ContinuousLinearMap.norm_restrictScalars]
  exact h.sampling_norm μ hy

theorem CenterGap.realSampling_sub_norm (h : CenterGap M N L) (hy : CenterSource y L)
    (hw : CenterSource w L) {δ : ℝ} (hδ : 0 ≤ δ) (hmove : ∀ᵐ t ∂μ, ‖y t - w t‖ ≤ δ) :
    ‖h.realSampling (μ := μ) hy - h.realSampling (μ := μ) hw‖ ≤
      3 * centerSampleNorm μ N * δ := by
  rw [realSampling, realSampling, ← ContinuousLinearMap.restrictScalars_sub,
    ContinuousLinearMap.norm_restrictScalars]
  exact h.sampling_sub_norm hy hw hδ hmove

/-- Compose the genuine sampling operator with a density response supplied by the center solver. -/
def CenterGap.realResponse (h : CenterGap M N L) (hy : CenterSource y L) (T : X →L[ℝ] Lp ℂ 2 μ) :
    X →L[ℝ] Traces N := (h.realSampling (μ := μ) hy).comp T

theorem CenterGap.realResponse_ae (h : CenterGap M N L) (hy : CenterSource y L)
    (T : X →L[ℝ] Lp ℂ 2 μ) (x : X) (j : Fin N) :
    trace (h.realResponse hy T x j) =ᵐ[logCircleMeasure]
      fun t => layerField μ y (T x) physicalH0 (samplePoint M j t) :=
  h.sampling_ae hy (T x) j

theorem CenterGap.realResponse_norm (h : CenterGap M N L) (hy : CenterSource y L)
    (T : X →L[ℝ] Lp ℂ 2 μ) :
    ‖h.realResponse hy T‖ ≤ centerSampleNorm μ N * ‖T‖ :=
  ((h.realSampling (μ := μ) hy).opNorm_comp_le T).trans
    (mul_le_mul_of_nonneg_right (h.realSampling_norm μ hy) (norm_nonneg T))

theorem CenterGap.realResponse_sub_norm (h : CenterGap M N L) (hy : CenterSource y L)
    (hw : CenterSource w L) (T U : X →L[ℝ] Lp ℂ 2 μ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hmove : ∀ᵐ t ∂μ, ‖y t - w t‖ ≤ δ) :
    ‖h.realResponse hy T - h.realResponse hw U‖ ≤
      centerSampleNorm μ N * (‖T - U‖ + 3 * δ * ‖U‖) := by
  have he : h.realResponse hy T - h.realResponse hw U =
      h.realResponse hy (T-U) + (h.realSampling (μ := μ) hy - h.realSampling (μ := μ) hw).comp U := by
    ext1 x
    simp only [realResponse, sub_apply, add_apply, ContinuousLinearMap.comp_apply, map_sub]
    abel
  rw [he]
  refine (norm_add_le (h.realResponse hy (T-U))
    ((h.realSampling (μ := μ) hy - h.realSampling (μ := μ) hw).comp U)).trans ?_
  refine (add_le_add (h.realResponse_norm hy (T-U))
    (((h.realSampling (μ := μ) hy - h.realSampling (μ := μ) hw).opNorm_comp_le U).trans
      (mul_le_mul_of_nonneg_right (h.realSampling_sub_norm hy hw hδ hmove)
        (norm_nonneg U)))).trans ?_
  exact le_of_eq (by ring)

/-- A simultaneous motion of the source points and variation of the density response.
The bound is local to the pair being compared, so no global shape extension is needed. -/
theorem CenterGap.realResponse_lip (h : CenterGap M N L) (hy : CenterSource y L)
    (hw : CenterSource w L) (T U : X →L[ℝ] Lp ℂ 2 μ) {δ A B V : ℝ} (hδ : 0 ≤ δ)
    (hA : 0 ≤ A) (hmove : ∀ᵐ t ∂μ, ‖y t - w t‖ ≤ A * δ)
    (hdiff : ‖T - U‖ ≤ B * δ) (hb : ‖U‖ ≤ V) :
    ‖h.realResponse hy T - h.realResponse hw U‖ ≤
      centerSampleNorm μ N * (B + 3 * A * V) * δ := by
  refine (h.realResponse_sub_norm hy hw T U (mul_nonneg hA hδ) hmove).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (add_le_add hdiff (mul_le_mul_of_nonneg_left hb (by positivity)))
    (centerSampleNorm_nonneg μ N)).trans ?_
  exact le_of_eq (by ring)

end ComposedResponse

end HankelArray
end FPW
