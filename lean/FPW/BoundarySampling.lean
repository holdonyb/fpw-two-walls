import FPW.HankelArrayBasic
import FPW.CrossDisk

/-!
# Sampling on all microdisk boundaries

The input can be controlled separately on each closed disk. Each output trace consists of
its Haar mean and its zero-mean Sobolev component, in the same norm as the inverse array.
The array equation applies its Dirichlet minus sign to the sampled field.
-/

noncomputable section
namespace FPW.HankelArray

open CircleSelf MeasureTheory AddCircle Set Filter
open scoped Real Topology ENNReal

local instance : Fact (0 < (2 : ℝ) * π) := ⟨by positivity⟩

variable {M B : ℝ} {N : ℕ} {f g : Field}

/-- A uniform value and Lipschitz bound on each closed disk separately. No regularity on
the intervening region is required. -/
structure SampleBound (M : ℝ) (N : ℕ) (f : Field) (B : ℝ) : Prop where
  hM : 0 < M
  nonneg : 0 ≤ B
  value : ∀ j : Fin N, ∀ x ∈ microClosedDisk M j, ‖f x‖ ≤ B
  lip : ∀ j : Fin N, ∀ x ∈ microClosedDisk M j, ∀ y ∈ microClosedDisk M j,
    ‖f x - f y‖ ≤ B * ‖x - y‖

theorem SampleBound.of_fderiv (hM : 0 < M) (hB : 0 ≤ B)
    (hv : ∀ j : Fin N, ∀ x ∈ microClosedDisk M j, ‖f x‖ ≤ B)
    (hd : ∀ j : Fin N, ∀ x ∈ microClosedDisk M j, DifferentiableAt ℝ f x)
    (hD : ∀ j : Fin N, ∀ x ∈ microClosedDisk M j, ‖fderiv ℝ f x‖ ≤ B) :
    SampleBound M N f B := by
  refine ⟨hM, hB, hv, fun j _ hx _ hy => ?_⟩
  exact (convex_closedBall (ringCenter j) (microRadius M j)).norm_image_sub_le_of_norm_fderiv_le
    (hd j) (hD j) hy hx

theorem planeSampleBound (hM : 0 < M) (N : ℕ) : SampleBound M N (planeWave 1 1) 1 := by
  refine SampleBound.of_fderiv hM zero_le_one (by intros; simp)
    (fun _ x _ => (hasFDerivAt_planeWave 1 1 x).differentiableAt) ?_
  intro j x hx
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun e => ?_
  rw [fderiv_planeWave_apply, norm_mul, norm_planeWave, planePhase_apply, star_one, one_mul,
    one_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul, one_mul,
    one_mul]
  exact Complex.abs_re_le_norm _

abbrev samplePoint (M : ℝ) {N : ℕ} (j : Fin N) : LogTheta → ℂ := CrossDisk.point M j

theorem samplePoint_dist (M : ℝ) (j : Fin N) (t : LogTheta) :
    ‖samplePoint M j t - ringCenter j‖ = microRadius M j := by
  simpa only [samplePoint, dist_eq_norm] using CrossDisk.point_dist M j t

theorem samplePoint_mem (M : ℝ) (j : Fin N) (t : LogTheta) :
    samplePoint M j t ∈ microClosedDisk M j := CrossDisk.point_mem M j t

def sampleCenter (N : ℕ) (f : Field) : Traces N :=
  WithLp.toLp 2 fun j : Fin N => ((f (ringCenter j), 0) : Trace)

theorem sampleCenter_ae (N : ℕ) (f : Field) (j : Fin N) :
    trace (sampleCenter N f j) =ᵐ[logCircleMeasure] fun _ => f (ringCenter j) := by
  filter_upwards [Lp.coeFn_zero ℂ 2 logCircleMeasure] with t ht
  change f (ringCenter j) + (0 : LogCircleL2) t = _
  rw [ht, Pi.zero_apply, add_zero]

namespace SampleBound

variable (h : SampleBound M N f B)
include h

theorem center_le (j : Fin N) : ‖sampleCenter N f j‖ ≤ B := by
  change ‖((f (ringCenter j), 0) : Trace)‖ ≤ B
  rw [Prod.norm_def, norm_zero]
  exact max_le (h.value j _ (Metric.mem_closedBall_self (microRadius_pos M j).le)) h.nonneg

theorem sample_cont (j : Fin N) : Continuous (f ∘ samplePoint M j) := by
  have hl : LipschitzOnWith ⟨B, h.nonneg⟩ f (microClosedDisk M j) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [dist_eq_norm, dist_eq_norm]
    exact h.lip j x hx y hy
  exact hl.continuousOn.comp_continuous (diskSource_continuous _ _) (samplePoint_mem M j)

theorem sample_shift (j : Fin N) (t : LogTheta) (r : ℝ) :
    ‖f (samplePoint M j t) - f (samplePoint M j (t + (r : LogTheta)))‖ ≤
      microRadius M j * B * ‖r‖ := by
  refine (h.lip j _ (samplePoint_mem M j t) _ (samplePoint_mem M j _)).trans ?_
  rw [mul_comm (microRadius M j) B, mul_assoc B]
  exact mul_le_mul_of_nonneg_left (CrossDisk.point_shift M j t r) h.nonneg

theorem tr_exists (j : Fin N) :
    ∃ q : Trace, trace q =ᵐ[logCircleMeasure] f ∘ samplePoint M j ∧ ‖q‖ ≤ B := by
  refine CrossDisk.trace_lift (h.sample_cont j) h.nonneg
    (fun t => h.value j _ (samplePoint_mem M j t)) (fun t r => ?_)
  have hR := ringRadius_nonneg N
  have hM := h.hM
  have hr : microRadius M j ≤ 1 := by
    apply (microRadius_le_envelope hM j).trans
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  exact (h.sample_shift j t r).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left h.nonneg hr) (norm_nonneg _))

def tr : Traces N := WithLp.toLp 2 (fun j => (h.tr_exists j).choose)

theorem tr_ae (j : Fin N) :
    trace (h.tr j) =ᵐ[logCircleMeasure] (fun t => f (samplePoint M j t)) :=
  (h.tr_exists j).choose_spec.1

theorem tr_le (j : Fin N) : ‖h.tr j‖ ≤ B := (h.tr_exists j).choose_spec.2

theorem tr_mean (j : Fin N) :
    (h.tr j).1 = ∫ t, f (samplePoint M j t) ∂logCircleMeasure :=
  (CrossDisk.trace_mean _).symm.trans (integral_congr_ae (h.tr_ae j))

theorem tr_sub_center_radius (j : Fin N) :
    ‖h.tr j - sampleCenter N f j‖ ≤ microRadius M j * B := by
  have hc := h.sample_cont j
  have hcenter : ringCenter j ∈ microClosedDisk M j :=
    Metric.mem_closedBall_self (microRadius_pos M j).le
  have hv (t : LogTheta) : ‖f (samplePoint M j t) - f (ringCenter j)‖ ≤ microRadius M j * B := by
    refine (h.lip j _ (samplePoint_mem M j t) _ hcenter).trans ?_
    rw [samplePoint_dist, mul_comm]
  have he (t : LogTheta) (r : ℝ) :
      ‖(f (samplePoint M j t) - f (ringCenter j)) -
        (f (samplePoint M j (t + (r : LogTheta))) - f (ringCenter j))‖ ≤
        microRadius M j * B * ‖r‖ := by
    rw [sub_sub_sub_cancel_right]
    exact h.sample_shift j t r
  obtain ⟨q, hq, hle⟩ := CrossDisk.trace_lift
    (f := fun t => f (samplePoint M j t) - f (ringCenter j)) (hc.sub continuous_const)
    (mul_nonneg (microRadius_pos M j).le h.nonneg) hv he
  have heq : h.tr j = q + sampleCenter N f j := by
    apply CrossDisk.trace_ext_ae
    filter_upwards [h.tr_ae j, CrossDisk.trace_add_ae q (sampleCenter N f j), hq,
      sampleCenter_ae N f j] with t ht ha hqt hct
    rw [ht, ha, hqt, hct, sub_add_cancel]
  rwa [heq, add_sub_cancel_right]

theorem tr_sub_center (j : Fin N) :
    ‖h.tr j - sampleCenter N f j‖ ≤ microEnvelope M N * B :=
  (h.tr_sub_center_radius j).trans
    (mul_le_mul_of_nonneg_right (microRadius_le_envelope h.hM j) h.nonneg)

theorem tr_norm : ‖h.tr‖ ≤ Real.sqrt (N : ℝ) * B :=
  norm_of_uniform _ h.nonneg h.tr_le

theorem center_norm : ‖sampleCenter N f‖ ≤ Real.sqrt (N : ℝ) * B :=
  norm_of_uniform _ h.nonneg h.center_le

theorem tr_sub_center_norm : ‖h.tr - sampleCenter N f‖ ≤
    Real.sqrt (N : ℝ) * (microEnvelope M N * B) :=
  norm_of_uniform _ (mul_nonneg (Real.exp_pos _).le h.nonneg) h.tr_sub_center

end SampleBound

theorem planeSampleMean (hM : 0 < M) (j : Fin N) :
    ‖(∫ t, planeWave 1 1 (samplePoint M j t) ∂logCircleMeasure) -
      planeWave 1 1 (ringCenter j)‖ ≤ microRadius M j := by
  have h := planeSampleBound hM N
  rw [← h.tr_mean j]
  exact (norm_fst_le (h.tr j - sampleCenter N (planeWave 1 1) j)).trans
    ((h.tr_sub_center_radius j).trans_eq (mul_one _))

theorem SampleBound.weaken {C : ℝ} (h : SampleBound M N f B) (hBC : B ≤ C) :
    SampleBound M N f C :=
  ⟨h.hM, h.nonneg.trans hBC, fun i x hx => (h.value i x hx).trans hBC,
    fun i x hx y hy => (h.lip i x hx y hy).trans
      (mul_le_mul_of_nonneg_right hBC (norm_nonneg _))⟩

theorem SampleBound.tr_sub {D E : ℝ} (h : SampleBound M N f B) (k : SampleBound M N g D)
    (u : SampleBound M N (f - g) E) : h.tr - k.tr = u.tr := by
  apply sub_eq_iff_eq_add.mpr
  ext1 i
  apply CrossDisk.trace_ext_ae
  filter_upwards [h.tr_ae i, k.tr_ae i, u.tr_ae i, CrossDisk.trace_add_ae (u.tr i) (k.tr i)]
    with t ht kt ut hat
  change trace (h.tr i) t = trace (u.tr i + k.tr i) t
  rw [ht, hat, ut, kt, Pi.sub_apply, sub_add_cancel]

theorem SampleBound.tr_sub_norm {D E : ℝ} (h : SampleBound M N f B)
    (k : SampleBound M N g D) (u : SampleBound M N (f - g) E) :
    ‖h.tr - k.tr‖ ≤ Real.sqrt (N:ℝ) * E := by
  rw [h.tr_sub k u]
  exact u.tr_norm

section LinearSampling

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {K : ℝ}
  (T : X →ₗ[ℂ] Field) (hT : ∀ x, SampleBound M N (T x) (K * ‖x‖))

def sampleLinear : X →ₗ[ℂ] Traces N where
  toFun x := (hT x).tr
  map_add' x y := by
    ext1 i
    apply CrossDisk.trace_ext_ae
    filter_upwards [(hT (x + y)).tr_ae i, (hT x).tr_ae i, (hT y).tr_ae i,
      CrossDisk.trace_add_ae ((hT x).tr i) ((hT y).tr i)] with t hxy hx hy hr
    change trace ((hT (x+y)).tr i) t = trace ((hT x).tr i + (hT y).tr i) t
    rw [hxy, hr, hx, hy, map_add, Pi.add_apply]
  map_smul' z x := by
    ext1 i
    apply CrossDisk.trace_ext_ae
    filter_upwards [(hT (z • x)).tr_ae i, (hT x).tr_ae i,
      CrossDisk.trace_smul_ae z ((hT x).tr i)] with t hzx hx hr
    change trace ((hT (z • x)).tr i) t = trace (z • (hT x).tr i) t
    rw [hzx, hr, hx, map_smul, Pi.smul_apply, smul_eq_mul]

def centerLinear (N : ℕ) : X →ₗ[ℂ] Traces N where
  toFun x := sampleCenter N (T x)
  map_add' x y := by
    ext1 i
    change ((T (x+y) (ringCenter i), 0) : Trace) =
      ((T x (ringCenter i), 0) : Trace) + ((T y (ringCenter i), 0) : Trace)
    rw [map_add, Pi.add_apply]
    exact Prod.ext rfl (add_zero _).symm
  map_smul' z x := by
    ext1 i
    change ((T (z • x) (ringCenter i), 0) : Trace) = z • ((T x (ringCenter i), 0) : Trace)
    rw [map_smul, Pi.smul_apply]
    exact Prod.ext rfl (smul_zero _).symm

def sampleOp : X →L[ℂ] Traces N :=
  (sampleLinear T hT).mkContinuous (Real.sqrt (N:ℝ) * K) fun x => by
    rw [mul_assoc]
    exact (hT x).tr_norm

def centerOp : X →L[ℂ] Traces N :=
  (centerLinear T N).mkContinuous (Real.sqrt (N:ℝ) * K) fun x => by
    rw [mul_assoc]
    exact (hT x).center_norm

theorem sampleOp_apply (x : X) : sampleOp T hT x = (hT x).tr := rfl
theorem centerOp_apply (x : X) : centerOp T hT x = sampleCenter N (T x) := rfl

theorem sampleOp_norm (hK : 0 ≤ K) : ‖sampleOp T hT‖ ≤ Real.sqrt (N:ℝ) * K := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [sampleOp_apply, mul_assoc]
  exact (hT x).tr_norm

theorem centerOp_norm (hK : 0 ≤ K) : ‖centerOp T hT‖ ≤ Real.sqrt (N:ℝ) * K := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [centerOp_apply, mul_assoc]
  exact (hT x).center_norm

theorem sampleOp_sub_centerOp_norm (hK : 0 ≤ K) :
    ‖sampleOp T hT - centerOp T hT‖ ≤ Real.sqrt (N:ℝ) * (microEnvelope M N * K) := by
  have he : 0 < microEnvelope M N := Real.exp_pos _
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [sub_apply, sampleOp_apply, centerOp_apply, mul_assoc, mul_assoc]
  exact (hT x).tr_sub_center_norm

end LinearSampling

end FPW.HankelArray
