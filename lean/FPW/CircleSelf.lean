import FPW.Prelude
import FPW.LogCircle
import FPW.Hankel
import FPW.HankelRadiator
import FPW.LayerInverse
import FPW.RingGeometry
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Inverting the exact circular self layer

All constants refer to Hankel.raw, whose logarithmic coefficient is beta.
The continuous radial remainder has a uniform derivative bound near zero.
A half-period shift on each nonzero mode controls the derivative of its
convolution without differentiating the angular chord at coincidence.
-/

noncomputable section
namespace FPW.CircleSelf
open MeasureTheory AddCircle Hankel Filter Set
open scoped Real ENNReal Convolution Topology

local instance : Fact (0 < (2 : ℝ) * π) := ⟨by positivity⟩

/-- Radii with chord distances at most 1. -/
structure Small (a : ℝ) : Prop where
  pos : 0 < a
  diam : 2 * a ≤ 1

variable {a : ℝ}

def L : ℝ := 3 * Real.sqrt π

theorem L_pos : 0 < L := by unfold L; positivity

/-- The radial remainder is defined continuously even at distance zero. -/
def tail (r : ℝ) : ℂ := if r = 0 then 0 else part r - constant

private theorem part_lip_pos {x y : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) (hy : y ∈ Ioc (0 : ℝ) 1) :
    ‖part x - part y‖ ≤ L * |x - y| := by
  rw [← Real.norm_eq_abs]
  refine (convex_Ioc (𝕜 := ℝ) (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (part_hasDerivAt ht.1).differentiableAt) ?_ hy hx
  intro t ht
  rw [(part_hasDerivAt ht.1).deriv]
  exact partD_coarse ht.1 ht.2

private theorem part_at_zero {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    ‖part x - constant‖ ≤ L * x := by
  apply le_of_tendsto ((tendsto_const_nhds (x := part x)).sub part_limit).norm
  filter_upwards [Ioc_mem_nhdsGT hx.1] with y hy
  refine (part_lip_pos hx ⟨hy.1, hy.2.trans hx.2⟩).trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr hy.2)]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ hy.1.le) L_pos.le

theorem tail_lip {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    ‖tail x - tail y‖ ≤ L * |x - y| := by
  rcases hx.1.eq_or_lt with h | h
  · subst x
    rcases hy.1.eq_or_lt with k | k
    · subst y
      simp
    · rw [norm_sub_rev]
      simpa [tail, k.ne', abs_of_pos k] using part_at_zero (x := y) ⟨k, hy.2⟩
  · rcases hy.1.eq_or_lt with k | k
    · subst y
      simpa [tail, h.ne', abs_of_pos h] using part_at_zero (x := x) ⟨h, hx.2⟩
    · simp only [tail, if_neg h.ne', if_neg k.ne', sub_sub_sub_cancel_right]
      exact part_lip_pos ⟨h, hx.2⟩ ⟨k, hy.2⟩

def chord (a : ℝ) (t : LogTheta) := a * ‖fourier 1 t - 1‖

def remKernel (a : ℝ) (t : LogTheta) := tail (chord a t)

theorem chord_mem (ha : Small a) (t : LogTheta) : chord a t ∈ Icc (0 : ℝ) 1 := by
  have h := norm_sub_le (fourier 1 t) 1
  rw [show ‖fourier 1 t‖ = 1 from Circle.norm_coe _, norm_one, one_add_one_eq_two] at h
  refine ⟨mul_nonneg ha.pos.le (norm_nonneg _), ?_⟩
  exact (mul_le_mul_of_nonneg_left h ha.pos.le).trans ((mul_comm _ _).le.trans ha.diam)

theorem rem_continuous (ha : Small a) : Continuous (remKernel a) := by
  have hl : LipschitzOnWith ⟨L, L_pos.le⟩ tail (Icc (0 : ℝ) 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [dist_eq_norm, Real.dist_eq]
    exact tail_lip hx hy
  have hc : Continuous (chord a) :=
    continuous_const.mul ((fourier 1).continuous.sub continuous_const).norm
  exact hl.continuousOn.comp_continuous hc (chord_mem ha)

theorem rem_sup (ha : Small a) (t : LogTheta) : ‖remKernel a t‖ ≤ L * (2 * a) := by
  have h := tail_lip (chord_mem ha t) (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩)
  rw [show tail 0 = 0 by simp [tail], sub_zero, sub_zero, abs_of_nonneg (chord_mem ha t).1] at h
  apply h.trans
  have h₁ := norm_sub_le (fourier 1 t) 1
  rw [show ‖fourier 1 t‖ = 1 from Circle.norm_coe _, norm_one, one_add_one_eq_two] at h₁
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left h₁ ha.pos.le).trans_eq (mul_comm a 2)) L_pos.le

private theorem point_shift (t : LogTheta) (h : ℝ) :
    ‖fourier 1 t - fourier 1 (t + (h : LogTheta))‖ ≤ ‖h‖ := by
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have he : fourier 1 (h : LogTheta) = Complex.exp (Complex.I * (h : ℂ)) := by
    rw [fourier_coe_apply]
    congr 1
    push_cast
    field_simp
  have hadd : fourier 1 (t + (h : LogTheta)) = fourier 1 t * fourier 1 (h : LogTheta) := by
    rw [fourier_apply, fourier_apply, fourier_apply, smul_add, toCircle_add, Circle.coe_mul]
  rw [norm_sub_rev, hadd, ← mul_sub_one, norm_mul,
    show ‖fourier 1 t‖ = 1 from Circle.norm_coe _, one_mul, he]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem rem_shift (ha : Small a) (t : LogTheta) (h : ℝ) :
    ‖remKernel a t - remKernel a (t + (h : LogTheta))‖ ≤ L * a * ‖h‖ := by
  refine (tail_lip (chord_mem ha t) (chord_mem ha _)).trans ?_
  unfold chord
  rw [← mul_sub, abs_mul, abs_of_pos ha.pos, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ ha.pos.le) L_pos.le
  apply (abs_norm_sub_norm_le _ _).trans
  rw [sub_sub_sub_cancel_right]
  exact point_shift _ _

def errBound (a : ℝ) : ℝ := L * π / 2 * a

theorem errBound_nonneg (ha : Small a) : 0 ≤ errBound a :=
  mul_nonneg (div_nonneg (mul_nonneg L_pos.le Real.pi_pos.le) zero_le_two) ha.pos.le

/-- Half-period cancellation supplies the missing factor |n|. -/
theorem rem_coeff (ha : Small a) (n : ℤ) :
    (n.natAbs : ℝ) * ‖fourierCoeff (remKernel a) n‖ ≤ errBound a := by
  by_cases hn : n = 0
  · simpa [hn] using errBound_nonneg ha
  let d : ℝ := (2 * π) / 2 / ((-n : ℤ) : ℝ)
  let F : LogTheta → ℂ := fun x => fourier (-n) x * remKernel a x
  have hi : Integrable F logCircleMeasure :=
    ((fourier (-n)).continuous.mul (rem_continuous ha)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hshift (t : LogTheta) :
      ‖F t + F (t + (d : LogTheta))‖ ≤ L * a * ‖d‖ := by
    unfold F d
    rw [fourier_add_half_inv_index (neg_ne_zero.mpr hn) (by positivity : 0 < 2 * π),
      neg_mul, ← sub_eq_add_neg, ← mul_sub, norm_mul,
      show ‖fourier (-n) t‖ = 1 from Circle.norm_coe _, one_mul]
    exact rem_shift ha t _
  have h := norm_integral_le_of_norm_le_const (μ := logCircleMeasure)
    (Filter.Eventually.of_forall hshift)
  rw [integral_add hi (hi.comp_add_right (d : LogTheta)), integral_add_right_eq_self,
    ← two_mul, norm_mul, probReal_univ, mul_one] at h
  have hd : ‖d‖ = π / (n.natAbs : ℝ) := by
    unfold d
    rw [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0), Real.norm_eq_abs, abs_div,
      abs_of_pos Real.pi_pos, Int.cast_neg, abs_neg, ← Int.cast_abs, ← Int.natCast_natAbs,
      Int.cast_natCast]
  rw [hd, ← mul_div_assoc, show ‖(2 : ℂ)‖ = 2 by norm_num] at h
  have hn' : 0 < (n.natAbs : ℝ) := by exact_mod_cast (show 0 < n.natAbs by omega)
  have hb := (le_div_iff₀ hn').mp h
  change (n.natAbs : ℝ) * ‖∫ x, F x ∂logCircleMeasure‖ ≤ errBound a
  unfold errBound
  linarith only [hb]

/-! ## Zero-mean convolution with the radial error -/

theorem rem_integrable (ha : Small a) : Integrable (remKernel a) logCircleMeasure :=
  (rem_continuous ha).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def remConv (a : ℝ) (f : LogCircleL2) (x : LogTheta) : ℂ :=
  ∫ t, f t * remKernel a (x - t) ∂logCircleMeasure

theorem remConv_memLp (ha : Small a) (f : LogCircleL2) :
    MemLp (remConv a f) 2 logCircleMeasure := by
  have hb : BddAbove (range fun x => ‖remKernel a x‖) :=
    ⟨L * (2 * a), by rintro _ ⟨x, rfl⟩; exact rem_sup ha x⟩
  have hc : Continuous (remConv a f) :=
    hb.continuous_convolution_right_of_integrable (ContinuousLinearMap.mul ℂ ℂ)
      ((Lp.memLp f).integrable (by norm_num)) (rem_continuous ha)
  exact hc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def remLp (ha : Small a) (f : LogCircleL2) : LogCircleL2 := (remConv_memLp ha f).toLp _

theorem remLp_coeff (ha : Small a) (f : LogCircleL2) (n : ℤ) :
    fourierCoeff (remLp ha f) n = fourierCoeff f n * fourierCoeff (remKernel a) n := by
  rw [remLp, fourierCoeff_congr_ae (MemLp.coeFn_toLp _)]
  have hf := (Lp.memLp f).integrable (by norm_num)
  have h := integral_convolution (ContinuousLinearMap.mul ℂ ℂ)
    (hf.fourier_smul (-n)) ((rem_integrable ha).fourier_smul (-n))
  refine Eq.trans ?_ h
  unfold fourierCoeff
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [smul_eq_mul, remConv, ← integral_const_mul, convolution_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have he : fourier (-n) y * fourier (-n) (x - y) = fourier (-n) x := by
    rw [fourier_apply, fourier_apply, fourier_apply, ← Circle.coe_mul,
      ← toCircle_add, ← smul_add, add_comm y, sub_add_cancel]
  dsimp only
  rw [ContinuousLinearMap.mul_apply', smul_eq_mul, smul_eq_mul, ← he]
  ring

theorem rem_bound_seq (ha : Small a) (f : LogCircleL2) (n : ℤ) :
    ‖logCircleWeighted (remLp ha f) n‖ ≤
      ‖((errBound a : ℂ) • fourierBasis.repr f) n‖ := by
  rw [logCircleWeighted, remLp_coeff, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    fourierBasis_repr, norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg (errBound_nonneg ha)]
  calc
    _ = (n.natAbs : ℝ) * ‖fourierCoeff (remKernel a) n‖ * ‖fourierCoeff f n‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (rem_coeff ha n) (norm_nonneg _)

theorem rem_H1 (ha : Small a) (f : logCircleSources) :
    LogCircleH1Zero (remLp ha f.val) := by
  refine ⟨by rw [remLp_coeff, logCircleSource_zero, zero_mul], ?_⟩
  exact (lp.memℓp _).mono' (rem_bound_seq ha f.val)

def remTrace (ha : Small a) (f : logCircleSources) : logCircleTraces :=
  ⟨(remLp ha f.val, logCircleGradient _ (rem_H1 ha f)), (rem_H1 ha f).1, fun _ => rfl⟩

theorem remTrace_bound (ha : Small a) (f : logCircleSources) :
    ‖remTrace ha f‖ ≤ errBound a * ‖f‖ := by
  rw [logCircleTrace_norm]
  calc
    _ ≤ ‖(errBound a : ℂ) • fourierBasis.repr f.val‖ :=
      lp.norm_mono (by norm_num) (rem_bound_seq ha f.val)
    _ = _ := by
      rw [norm_smul, LinearIsometryEquiv.norm_map, Complex.norm_real,
        Real.norm_of_nonneg (errBound_nonneg ha)]
      rfl

private theorem coeff_add (f g : LogCircleL2) (n : ℤ) :
    fourierCoeff (f + g : LogCircleL2) n = fourierCoeff f n + fourierCoeff g n := by
  rw [← fourierBasis_repr, map_add, lp.coeFn_add, Pi.add_apply,
    fourierBasis_repr, fourierBasis_repr]

private theorem coeff_smul (c : ℂ) (f : LogCircleL2) (n : ℤ) :
    fourierCoeff (c • f : LogCircleL2) n = c * fourierCoeff f n := by
  rw [← fourierBasis_repr, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    fourierBasis_repr]

def remLinear (ha : Small a) : logCircleSources →ₗ[ℂ] logCircleTraces where
  toFun := remTrace ha
  map_add' f g := by
    apply logCircleTrace_ext
    change remLp ha (f.val + g.val) = remLp ha f.val + remLp ha g.val
    apply (@fourierBasis (2 * π) _).repr.injective
    apply lp.ext
    funext n
    rw [fourierBasis_repr, fourierBasis_repr, coeff_add, remLp_coeff, remLp_coeff,
      remLp_coeff, coeff_add, add_mul]
  map_smul' c f := by
    apply logCircleTrace_ext
    change remLp ha (c • f.val) = c • remLp ha f.val
    apply (@fourierBasis (2 * π) _).repr.injective
    apply lp.ext
    funext n
    rw [fourierBasis_repr, fourierBasis_repr, coeff_smul, remLp_coeff, remLp_coeff,
      coeff_smul, mul_assoc]

def remOperator (ha : Small a) : logCircleSources →L[ℂ] logCircleTraces :=
  (remLinear ha).mkContinuous (errBound a) (remTrace_bound ha)

theorem rem_opNorm (ha : Small a) : ‖remOperator ha‖ ≤ L * π / 2 * a :=
  ContinuousLinearMap.opNorm_le_bound _ (errBound_nonneg ha) (remTrace_bound ha)

theorem remOperator_ae (ha : Small a) (f : logCircleSources) :
    ((remOperator ha f).val.1 : LogTheta → ℂ) =ᵐ[logCircleMeasure] remConv a f.val :=
  (remConv_memLp ha f.val).coeFn_toLp

/-! ## Split density coordinates -/

abbrev Density := ℂ × logCircleSources
abbrev Trace := ℂ × logCircleTraces

def density (p : Density) (t : LogTheta) : ℂ := p.1 + p.2.val t
def trace (q : Trace) (t : LogTheta) : ℂ := q.1 + q.2.val.1 t

theorem density_memLp (p : Density) : MemLp (density p) 2 logCircleMeasure :=
  (memLp_const p.1).add (Lp.memLp p.2.val)

theorem density_mean (p : Density) : (∫ t, density p t ∂logCircleMeasure) = p.1 := by
  have hz := logCircleSource_zero p.2
  simp only [fourierCoeff, neg_zero, fourier_zero, one_smul] at hz
  unfold density
  rw [integral_add (integrable_const _) ((Lp.memLp p.2.val).integrable (by norm_num)),
    hz, add_zero, integral_const, probReal_univ, one_smul]

theorem density_norm_le (p : Density) :
    ‖(density_memLp p).toLp (density p)‖ ≤ 2 * ‖p‖ := by
  have he : (density_memLp p).toLp (density p) =
      Lp.const 2 logCircleMeasure p.1 + p.2.val := by
    apply Lp.ext
    filter_upwards [(density_memLp p).coeFn_toLp,
      Lp.coeFn_add (Lp.const 2 logCircleMeasure p.1) p.2.val,
      Lp.coeFn_const 2 logCircleMeasure p.1] with t ht hu hv
    rw [ht, hu, Pi.add_apply, hv]
    rfl
  rw [he]
  apply (norm_add_le _ _).trans
  have hconst : ‖Lp.const 2 logCircleMeasure p.1‖ ≤ ‖p.1‖ := by
    simpa only [probReal_univ, Real.one_rpow, mul_one] using
      (Lp.norm_const_le (p := 2) (μ := logCircleMeasure) p.1)
  change _ + ‖p.2‖ ≤ _
  rw [two_mul ‖p‖, Prod.norm_def]
  exact add_le_add (hconst.trans (le_max_left _ _)) (le_max_right _ _)

/-! ## The scalar diagonal and the small-radius conditions -/

def lead (a : ℝ) : ℂ := beta * (Real.log a : ℂ)

def mean (a : ℝ) : ℂ :=
  (lead a + constant) + ∫ t, remKernel a t ∂logCircleMeasure

def meanBound := ‖constant‖ + L

theorem meanBound_pos : 0 < meanBound := add_pos_of_nonneg_of_pos (norm_nonneg _) L_pos

theorem mean_error (ha : Small a) : ‖mean a - (lead a + constant)‖ ≤ L * (2 * a) := by
  rw [mean, add_sub_cancel_left]
  simpa only [probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := logCircleMeasure)
      (Filter.Eventually.of_forall (rem_sup ha))

theorem mean_lead_error (ha : Small a) : ‖mean a - lead a‖ ≤ meanBound := by
  calc
    _ = ‖mean a - (lead a + constant) + constant‖ := by congr 1; ring
    _ ≤ _ := by
      apply (norm_add_le _ _).trans
      rw [meanBound, add_comm ‖constant‖ L]
      exact add_le_add (mean_error ha |>.trans (mul_le_of_le_one_right L_pos.le ha.diam))
        le_rfl

structure Good (a : ℝ) : Prop extends Small a where
  gap : 2 * meanBound ≤ ‖lead a‖
  perturb : 4 * errBound a ≤ ‖beta‖

theorem lead_pos (ha : Good a) : 0 < ‖lead a‖ :=
  (mul_pos zero_lt_two meanBound_pos).trans_le ha.gap

theorem mean_lower (ha : Good a) : ‖lead a‖ / 2 ≤ ‖mean a‖ := by
  have h := norm_le_norm_sub_add (lead a) (mean a)
  rw [norm_sub_rev] at h
  linarith only [h, ha.gap, mean_lead_error ha.toSmall]

theorem mean_ne (ha : Good a) : mean a ≠ 0 :=
  norm_pos_iff.mp ((half_pos (lead_pos ha)).trans_le (mean_lower ha))

/-- Uniform admissibility for the actual radii in equation (6). -/
theorem eventually_good {M : ℝ} (hM : 0 < M) :
    ∀ᶠ N : ℕ in atTop, ∀ j : Fin N, Good (microRadius M j) := by
  have hβ := norm_pos_iff.mpr beta_ne
  have hL := L_pos
  filter_upwards [eventually_microRadius_lt hM (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_microRadius_lt hM (Real.exp_pos (-(2 * meanBound / ‖beta‖))),
    eventually_microRadius_lt hM (by positivity : 0 < ‖beta‖ / (2 * L * π))] with N hd hg he j
  have hp := microRadius_pos M j
  refine ⟨⟨hp, by linarith only [hd j]⟩, ?_, ?_⟩
  · have hlog := Real.log_lt_log hp (hg j)
    rw [Real.log_exp] at hlog
    rw [lead, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    apply (div_le_iff₀' hβ).mp
    exact (le_neg.mpr (by linarith only [hlog])).trans (neg_le_abs _)
  · have h := (lt_div_iff₀' (show 0 < 2 * L * π by positivity)).mp (he j)
    unfold errBound
    linarith only [h]

/-- Uniform first-order control of the scalar reciprocal, in the original units. -/
theorem inverse_mean_error (ha : Good a) :
    ‖(mean a)⁻¹ - (lead a)⁻¹‖ ≤ 2 * meanBound / ‖lead a‖ ^ 2 := by
  have hl := lead_pos ha
  have hm := norm_pos_iff.mpr (mean_ne ha)
  have he : (mean a)⁻¹ - (lead a)⁻¹ = (lead a - mean a) / (mean a * lead a) := by
    field_simp [mean_ne ha, norm_pos_iff.mp hl]
  rw [he, norm_div, norm_mul, norm_sub_rev]
  calc
    _ ≤ meanBound / (‖mean a‖ * ‖lead a‖) :=
      div_le_div_of_nonneg_right (mean_lead_error ha.toSmall) (by positivity)
    _ ≤ meanBound / (‖lead a‖ / 2 * ‖lead a‖) :=
      div_le_div_of_nonneg_left meanBound_pos.le
        (by positivity) (mul_le_mul_of_nonneg_right (mean_lower ha) hl.le)
    _ = _ := by ring

/-! ## Nonconstant block, retaining the true remainder -/

def principal := logCircleEquiv beta beta_ne

def defect (a : ℝ) := 2 / ‖beta‖ * errBound a

theorem defect_le_half (ha : Good a) : defect a ≤ 1 / 2 := by
  rw [defect, div_mul_eq_mul_div]
  apply (div_le_iff₀ (norm_pos_iff.mpr beta_ne)).mpr
  linarith only [ha.perturb]

theorem preconditioned (ha : Small a) :
    ‖principal.symm.toContinuousLinearMap.comp (remOperator ha)‖ ≤ defect a := by
  have h : ‖principal.symm.toContinuousLinearMap‖ ≤ 2 / ‖beta‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      (fun g => (logCircleFromTraces_norm beta g).le)
  exact (principal.symm.toContinuousLinearMap.opNorm_comp_le _).trans
    (mul_le_mul h (rem_opNorm ha) (norm_nonneg (remOperator ha)) (by positivity))

def restOp (ha : Small a) : logCircleSources →L[ℂ] logCircleTraces :=
  principal.toContinuousLinearMap + remOperator ha

def restEquiv (ha : Good a) : logCircleSources ≃L[ℂ] logCircleTraces :=
  let h := layer_existsUnique (preconditioned ha.toSmall)
    ((defect_le_half ha).trans_lt (by norm_num : (1 : ℝ) / 2 < 1))
  ContinuousLinearEquiv.ofBijective (restOp ha.toSmall)
    (LinearMap.ker_eq_bot.mpr (fun _ y he => (h (restOp ha.toSmall y)).unique he rfl))
    (LinearMap.range_eq_top.mpr (fun g => (h g).exists))

theorem restEquiv_apply (ha : Good a) (f : logCircleSources) :
    restEquiv ha f = principal f + remOperator ha.toSmall f := rfl

theorem rest_inverse_bounds (ha : Good a) (g : logCircleTraces) :
    ‖(restEquiv ha).symm g‖ ≤ ‖principal.symm g‖ / (1 - defect a) ∧
    ‖(restEquiv ha).symm g - principal.symm g‖ ≤
      defect a / (1 - defect a) * ‖principal.symm g‖ := by
  apply layer_solution_bounds (preconditioned ha.toSmall)
    ((defect_le_half ha).trans_lt (by norm_num))
  rw [← restEquiv_apply ha, ContinuousLinearEquiv.apply_symm_apply]

theorem rest_inverse_le (ha : Good a) (g : logCircleTraces) :
    ‖(restEquiv ha).symm g‖ ≤ 4 / ‖beta‖ * ‖g‖ := by
  have he : ‖principal.symm g‖ = 2 / ‖beta‖ * ‖g‖ := logCircleFromTraces_norm beta g
  refine (rest_inverse_bounds ha g).1.trans ?_
  calc
    _ ≤ ‖principal.symm g‖ / (1 / 2 : ℝ) := by
      apply div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num)
      linarith only [defect_le_half ha]
    _ = _ := by rw [he]; ring

/-! ## Exact single-disk inverse and the uniform ring estimates -/

def scalarIso (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    (z : ℂ) (hz : z ≠ 0) : X ≃L[ℂ] X where
  toFun x := z • x
  invFun y := z⁻¹ • y
  left_inv x := inv_smul_smul₀ hz x
  right_inv y := smul_inv_smul₀ hz y
  map_add' x y := smul_add z x y
  map_smul' w x := smul_comm z w x
  continuous_toFun := continuous_const.smul continuous_id
  continuous_invFun := continuous_const.smul continuous_id

/-- The response z times raw has a scalar mean block and a decoupled
zero-mean block. The geometric boundary identity is proved below. -/
def scaledEquiv (z : ℂ) (hz : z ≠ 0) {a : ℝ} (ha : Good a) : Density ≃L[ℂ] Trace :=
  (scalarIso ℂ (z * mean a) (mul_ne_zero hz (mean_ne ha))).prodCongr
    ((restEquiv ha).trans (scalarIso logCircleTraces z hz))

theorem scaledEquiv_mean (z : ℂ) (hz : z ≠ 0) (ha : Good a) (p : Density) :
    (scaledEquiv z hz ha p).1 = z * mean a * p.1 := rfl

theorem scaledEquiv_symm_mean (z : ℂ) (hz : z ≠ 0) (ha : Good a) (q : Trace) :
    ((scaledEquiv z hz ha).symm q).1 = (z * mean a)⁻¹ * q.1 := rfl

theorem scaledEquiv_symm_rest (z : ℂ) (hz : z ≠ 0) (ha : Good a) (q : Trace) :
    ‖((scaledEquiv z hz ha).symm q).2‖ ≤ 4 / (‖z‖ * ‖beta‖) * ‖q.2‖ := by
  change ‖(restEquiv ha).symm (z⁻¹ • q.2)‖ ≤ _
  refine (rest_inverse_le ha _).trans_eq ?_
  rw [norm_smul, norm_inv]
  ring

theorem micro_lead_lower {M : ℝ} (hM : 0 < M) {N : ℕ} (j : Fin N) :
    ‖beta‖ * (π * Real.sqrt (N : ℝ) / (6 * M)) ≤ ‖lead (microRadius M j)‖ := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have hR := ringRadius_pos (Nat.zero_lt_of_lt j.isLt)
  have hw : 0 < ringWeight j := lt_of_lt_of_le zero_lt_one (ringWeight_bounds j).1
  have hs : Real.sqrt (ringRadius N) ≤ Real.sqrt (N : ℝ) :=
    Real.sqrt_le_sqrt (by unfold ringRadius; linarith only [hN])
  rw [lead, norm_mul, Complex.norm_real, Real.norm_eq_abs, microRadius,
    Real.log_exp, abs_neg, abs_of_pos (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ π * Real.sqrt (N : ℝ) / (6 * M) * (2 * M * Real.sqrt (N : ℝ) * 3) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hs (by positivity)) (ringWeight_bounds j).2
        hw.le (by positivity)
    _ = π * Real.sqrt (N : ℝ) ^ 2 := by field_simp; norm_num
    _ = _ := by rw [Real.sq_sqrt hN.le]

def meanScale (M : ℝ) (z : ℂ) := 12 * M / (π * ‖z‖ * ‖beta‖)

/-- The actual mean inverse has the uniform N^(-1/2) bound. -/
theorem scaled_mean_micro_bound (z : ℂ) (hz : z ≠ 0) {M : ℝ} (hM : 0 < M)
    {N : ℕ} (j : Fin N) (ha : Good (microRadius M j)) :
    ‖(z * mean (microRadius M j))⁻¹‖ ≤ meanScale M z / Real.sqrt (N : ℝ) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have hβ := norm_pos_iff.mpr beta_ne
  have hz' := norm_pos_iff.mpr hz
  have h := (div_le_div_of_nonneg_right (micro_lead_lower hM j) zero_le_two).trans
    (mean_lower ha)
  rw [norm_inv, norm_mul, ← one_div]
  refine (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left h hz'.le)).trans_eq ?_
  unfold meanScale
  field_simp
  ring

theorem scaledEquiv_symm_mean_micro (z : ℂ) (hz : z ≠ 0) {M : ℝ} (hM : 0 < M)
    {N : ℕ} (j : Fin N) (ha : Good (microRadius M j)) (q : Trace) :
    ‖((scaledEquiv z hz ha).symm q).1‖ ≤ meanScale M z / Real.sqrt (N : ℝ) * ‖q.1‖ := by
  rw [scaledEquiv_symm_mean, norm_mul]
  exact mul_le_mul_of_nonneg_right (scaled_mean_micro_bound z hz hM j ha) (norm_nonneg _)

/-- Uniform error when only the leading logarithmic multiplier is inverted. -/
theorem scaled_reciprocal_error (z : ℂ) (ha : Good a) :
    ‖(z * mean a)⁻¹ - (z * lead a)⁻¹‖ ≤
      ‖z⁻¹‖ * (2 * meanBound / ‖lead a‖ ^ 2) := by
  rw [mul_inv, mul_inv, ← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (inverse_mean_error ha) (norm_nonneg _)

/-! ## The actual single-layer trace on the physical circle -/

/-- The diagonal is excluded because the normalized radial remainder
uses its continuous extension there. -/
theorem kernel_off_diagonal (ha : Small a) (c : ℂ) {x y : LogTheta} (hne : y ≠ x) :
    raw ‖diskSource c a x - diskSource c a y‖ =
      (lead a + constant) + beta * logCircleKernel (x - y) + remKernel a (x - y) := by
  have hh : fourier 1 x ≠ fourier 1 y := by
    rw [fourier_apply, fourier_apply, one_zsmul, one_zsmul]
    exact fun h => hne ((injective_toCircle (by positivity : (2 : ℝ) * π ≠ 0)) (Subtype.ext h)).symm
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hh)
  have he : ‖fourier 1 (x - y) - 1‖ = ‖fourier 1 x - fourier 1 y‖ := by
    have hm : fourier 1 (x - y) * fourier 1 y = fourier 1 x := by
      rw [fourier_apply, fourier_apply, fourier_apply, ← Circle.coe_mul,
        ← toCircle_add, ← smul_add, sub_add_cancel]
    calc
      _ = ‖(fourier 1 (x - y) - 1) * fourier 1 y‖ := by
        rw [norm_mul, show ‖fourier 1 y‖ = 1 from Circle.norm_coe _, mul_one]
      _ = _ := by rw [sub_mul, one_mul, hm]
  have hd : ‖diskSource c a x - diskSource c a y‖ = a * ‖fourier 1 x - fourier 1 y‖ := by
    rw [diskSource, diskSource, add_sub_add_left_eq_sub, ← mul_sub, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg ha.pos.le]
  rw [hd, lead, logCircleKernel_sub, remKernel, chord, he, tail, if_neg (mul_pos ha.pos hp).ne',
    part, Real.log_mul ha.pos.ne' hp.ne']
  push_cast
  ring

private theorem density_kernel_integral (p : Density) (K : LogTheta → ℂ)
    (hK : Integrable K logCircleMeasure) (x : LogTheta)
    (hxf : Integrable (fun y => p.2.val y * K (x - y)) logCircleMeasure) :
    (∫ y, density p y * K (x - y) ∂logCircleMeasure) =
      p.1 * (∫ y, K y ∂logCircleMeasure) +
        (∫ y, p.2.val y * K (x - y) ∂logCircleMeasure) := by
  simp only [density, add_mul]
  rw [integral_add ((hK.comp_sub_left x).const_mul p.1) hxf, integral_const_mul,
    integral_sub_left_eq_self]

private theorem log_mean_zero : (∫ y, logCircleKernel y ∂logCircleMeasure) = 0 := by
  have h := logCircleKernel_coeff 0
  simp only [logCircleCoeff_zero, fourierCoeff, neg_zero, fourier_zero, one_smul] at h
  exact h

theorem restEquiv_ae (ha : Good a) (f : logCircleSources) :
    ((restEquiv ha f).val.1 : LogTheta → ℂ) =ᵐ[logCircleMeasure]
      (fun x => beta * (∫ y, f.val y * logCircleKernel (x - y) ∂logCircleMeasure) +
        remConv a f.val x) := by
  rw [restEquiv_apply]
  refine (Lp.coeFn_add (principal f).val.1 (remOperator ha.toSmall f).val.1).trans ?_
  filter_upwards [logCircleEquiv_ae beta beta_ne f, remOperator_ae ha.toSmall f] with x hl he
  rw [Pi.add_apply, principal, hl, he, ← integral_sub_left_eq_self _ logCircleMeasure x]
  simp only [sub_sub_cancel, mul_comm (logCircleKernel _) _]

/-- On the actual disk, the two split Fourier blocks realize the mean and
the zero-mean part of one and the same boundary integral. -/
theorem scaledEquiv_boundary_ae (z : ℂ) (hz : z ≠ 0) (ha : Good a) (c : ℂ) (p : Density) :
    trace (scaledEquiv z hz ha p) =ᵐ[logCircleMeasure]
      (fun x => layerField logCircleMeasure (diskSource c a) (density p)
        (fun r => z * raw r) (diskSource c a x)) := by
  have hf := (Lp.memLp p.2.val).integrable (by norm_num)
  have hρ := (density_memLp p).integrable (by norm_num)
  have hK := logCircleKernel_integrable
  have hE := rem_integrable ha.toSmall
  have hl := hf.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hK
  have he := hf.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hE
  have hl' := hρ.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hK
  have he' := hρ.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hE
  filter_upwards [hl.prod_right_ae, he.prod_right_ae, hl'.prod_right_ae, he'.prod_right_ae,
    Lp.coeFn_smul z (restEquiv ha p.2).val.1, restEquiv_ae ha p.2] with x hxl hxe hxl' hxe' hs hr
  change Integrable (fun y => p.2.val y * logCircleKernel (x - y)) logCircleMeasure at hxl
  change Integrable (fun y => p.2.val y * remKernel a (x - y)) logCircleMeasure at hxe
  change Integrable (fun y => density p y * logCircleKernel (x - y)) logCircleMeasure at hxl'
  change Integrable (fun y => density p y * remKernel a (x - y)) logCircleMeasure at hxe'
  change z * mean a * p.1 + (z • (restEquiv ha p.2).val.1 : LogCircleL2) x = _
  rw [hs, Pi.smul_apply, smul_eq_mul, hr]
  symm
  calc
    _ = z * (∫ y, ((lead a + constant) * density p y +
            beta * (density p y * logCircleKernel (x - y))) +
          density p y * remKernel a (x - y) ∂logCircleMeasure) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [logCircle_ae_ne x] with y hy
      rw [kernel_off_diagonal ha.toSmall c hy]
      ring
    _ = _ := by
      have h₀ := hρ.const_mul (lead a + constant)
      have h₁ := hxl'.const_mul beta
      have h₂ : Integrable (fun y => (lead a + constant) * density p y +
          beta * (density p y * logCircleKernel (x - y))) logCircleMeasure := h₀.add h₁
      rw [integral_add h₂ hxe', integral_add h₀ h₁, integral_const_mul, density_mean,
        integral_const_mul, density_kernel_integral p _ hK x hxl, log_mean_zero,
        density_kernel_integral p _ hE x hxe]
      unfold mean remConv
      ring

/-! ## Physical normalization and the inverse multiplier at the ring radii -/

def reciprocalScale (M : ℝ) (z : ℂ) : ℝ :=
  ‖z⁻¹‖ * (2 * meanBound) * (6 * M) ^ 2 / (‖beta‖ * π) ^ 2

theorem scaled_reciprocal_micro (z : ℂ) {M : ℝ} (hM : 0 < M)
    {N : ℕ} (j : Fin N) (ha : Good (microRadius M j)) :
    ‖(z * mean (microRadius M j))⁻¹ - (z * lead (microRadius M j))⁻¹‖ ≤
      reciprocalScale M z / (N : ℝ) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have hβ := norm_pos_iff.mpr beta_ne
  have h₀ := meanBound_pos
  have h := pow_le_pow_left₀ (by positivity) (micro_lead_lower hM j) 2
  refine (scaled_reciprocal_error z ha).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * meanBound) (by positivity) h)
      (norm_nonneg z⁻¹)).trans_eq ?_
  unfold reciprocalScale
  rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hN.le]
  field_simp

def physicalScale : ℂ := hankelLogFactor / beta

theorem physicalScale_ne : physicalScale ≠ 0 := div_ne_zero hankelLogFactor_ne beta_ne

theorem physicalScale_raw (r : ℝ) : physicalScale * raw r = hankelLogFactor * hankel0 r := by
  unfold physicalScale hankel0
  ring

/-- The sign is positive for the inverse itself. Dirichlet data equal to
minus the incident wave give the negative imaginary leading density. -/
theorem physical_lead_inv {M : ℝ} (_hM : 0 < M) {N : ℕ} (j : Fin N) :
    (physicalScale * lead (microRadius M j))⁻¹ =
      Complex.I * ((M * Real.sqrt (ringRadius N) * ringWeight j / (N : ℝ) : ℝ) : ℂ) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have hR := ringRadius_pos (Nat.zero_lt_of_lt j.isLt)
  have hw : 0 < ringWeight j := lt_of_lt_of_le zero_lt_one (ringWeight_bounds j).1
  have hβ := beta_ne
  have hI := Complex.I_ne_zero
  rw [physicalScale, hankelLogFactor, lead, microRadius, Real.log_exp]
  push_cast
  field_simp
  rw [Complex.I_sq]
  ring

theorem physical_reciprocal_micro {M : ℝ} (hM : 0 < M)
    {N : ℕ} (j : Fin N) (ha : Good (microRadius M j)) :
    ‖(physicalScale * mean (microRadius M j))⁻¹ -
      Complex.I * ((M * Real.sqrt (ringRadius N) * ringWeight j / (N : ℝ) : ℝ) : ℂ)‖ ≤
      reciprocalScale M physicalScale / (N : ℝ) := by
  rw [← physical_lead_inv hM j]
  exact scaled_reciprocal_micro physicalScale hM j ha

/-! ## The split coordinates cover the full L² source space -/

private theorem const_zero_mode (z : ℂ) :
    fourierCoeff ((Lp.const 2 logCircleMeasure z) : LogTheta → ℂ) 0 = z := by
  rw [fourierCoeff_congr_ae (Lp.coeFn_const 2 logCircleMeasure z)]
  simp only [fourierCoeff, neg_zero, fourier_zero, one_smul, Function.const_apply,
    integral_const, probReal_univ]

def splitSource (f : LogCircleL2) : Density :=
  (fourierCoeff f 0, ⟨f - Lp.const 2 logCircleMeasure (fourierCoeff f 0), by
    change fourierCoeff (f - Lp.const 2 logCircleMeasure (fourierCoeff f 0) : LogCircleL2) 0 = 0
    rw [← fourierBasis_repr, map_sub, lp.coeFn_sub, Pi.sub_apply, fourierBasis_repr,
      fourierBasis_repr, const_zero_mode, sub_self]⟩)

theorem splitSource_norm_le (f : LogCircleL2) : ‖splitSource f‖ ≤ 2 * ‖f‖ := by
  have h : ‖fourierCoeff f 0‖ ≤ ‖f‖ := by
    rw [← fourierBasis_repr, ← LinearIsometryEquiv.norm_map
      (@fourierBasis (2 * π) _).repr f]
    exact lp.norm_apply_le_norm (by norm_num) _ _
  have hc : ‖Lp.const 2 logCircleMeasure (fourierCoeff f 0)‖ ≤ ‖fourierCoeff f 0‖ := by
    simpa only [probReal_univ, Real.one_rpow, mul_one] using
      (Lp.norm_const_le (p := 2) (μ := logCircleMeasure) (fourierCoeff f 0))
  rw [Prod.norm_def, two_mul ‖f‖]
  exact max_le (h.trans (le_add_of_nonneg_right (norm_nonneg _)))
    ((norm_sub_le _ _).trans (add_le_add le_rfl (hc.trans h)))

def densityLinearEquiv : Density ≃ₗ[ℂ] LogCircleL2 where
  toFun p := Lp.constₗ 2 logCircleMeasure ℂ p.1 + p.2.val
  invFun := splitSource
  left_inv p := by
    have h : fourierCoeff (Lp.const 2 logCircleMeasure p.1 + p.2.val : LogCircleL2) 0 = p.1 := by
      rw [coeff_add, const_zero_mode, logCircleSource_zero, add_zero]
    apply Prod.ext
    · exact h
    · apply Subtype.ext
      change Lp.const 2 logCircleMeasure p.1 + p.2.val -
        Lp.const 2 logCircleMeasure (fourierCoeff
          (Lp.const 2 logCircleMeasure p.1 + p.2.val : LogCircleL2) 0) = p.2.val
      rw [h, add_sub_cancel_left]
  right_inv f := by
    exact add_sub_cancel _ _
  map_add' p q := by
    change Lp.constₗ 2 logCircleMeasure ℂ (p.1 + q.1) + (p.2.val + q.2.val) = _
    rw [map_add]
    abel
  map_smul' z p := by
    change Lp.constₗ 2 logCircleMeasure ℂ (z • p.1) + z • p.2.val =
      z • (Lp.constₗ 2 logCircleMeasure ℂ p.1 + p.2.val)
    rw [map_smul, smul_add]

theorem densityLinearEquiv_ae (p : Density) :
    (densityLinearEquiv p : LogTheta → ℂ) =ᵐ[logCircleMeasure] density p := by
  refine (Lp.coeFn_add (Lp.const 2 logCircleMeasure p.1) p.2.val).trans ?_
  filter_upwards [Lp.coeFn_const 2 logCircleMeasure p.1] with x hx
  rw [Pi.add_apply, hx]
  rfl

def densityEquiv : Density ≃L[ℂ] LogCircleL2 :=
  densityLinearEquiv.toContinuousLinearEquivOfBounds 2 2 (fun p => by
    have h : densityLinearEquiv p = (density_memLp p).toLp (density p) :=
      Lp.ext ((densityLinearEquiv_ae p).trans (density_memLp p).coeFn_toLp.symm)
    rw [h]
    exact density_norm_le p) splitSource_norm_le

theorem densityEquiv_ae (p : Density) :
    (densityEquiv p : LogTheta → ℂ) =ᵐ[logCircleMeasure] density p :=
  densityLinearEquiv_ae p

theorem trace_mean (q : Trace) : (∫ t, trace q t ∂logCircleMeasure) = q.1 := by
  have hz := (logCircleTrace_H1 q.2).1
  simp only [fourierCoeff, neg_zero, fourier_zero, one_smul] at hz
  unfold trace
  rw [integral_add (integrable_const _) ((Lp.memLp q.2.val.1).integrable (by norm_num)),
    hz, add_zero, integral_const, probReal_univ, one_smul]

theorem trace_ext {q q' : Trace} (h : trace q =ᵐ[logCircleMeasure] trace q') : q = q' := by
  have he : q.1 = q'.1 := by
    rw [← trace_mean q, ← trace_mean q']
    exact integral_congr_ae h
  refine Prod.ext he (logCircleTrace_ext (Lp.ext ?_))
  filter_upwards [h] with x hx
  unfold trace at hx
  rw [he] at hx
  exact add_left_cancel hx

/-- The actual self layer acting on all of Haar L². Its range is
represented by the mean and the graph of the zero-mean Fourier derivative. -/
def selfLayer (z : ℂ) (hz : z ≠ 0) (ha : Good a) : LogCircleL2 ≃L[ℂ] Trace :=
  densityEquiv.symm.trans (scaledEquiv z hz ha)

theorem selfLayer_ae (z : ℂ) (hz : z ≠ 0) (ha : Good a) (c : ℂ) (f : LogCircleL2) :
    trace (selfLayer z hz ha f) =ᵐ[logCircleMeasure]
      (fun x => layerField logCircleMeasure (diskSource c a) f
        (fun r => z * raw r) (diskSource c a x)) := by
  have hf := densityEquiv_ae (densityEquiv.symm f)
  rw [ContinuousLinearEquiv.apply_symm_apply] at hf
  refine (scaledEquiv_boundary_ae z hz ha c (densityEquiv.symm f)).trans ?_
  exact Filter.Eventually.of_forall fun _ =>
    integral_congr_ae (hf.symm.mono fun _ hy => congrArg (· * _) hy)

theorem selfLayer_existsUnique (z : ℂ) (hz : z ≠ 0) (ha : Good a) (c : ℂ) (q : Trace) :
    ∃! f : LogCircleL2, trace q =ᵐ[logCircleMeasure]
      (fun x => layerField logCircleMeasure (diskSource c a) f
        (fun r => z * raw r) (diskSource c a x)) := by
  refine ⟨(selfLayer z hz ha).symm q, ?_, ?_⟩
  · simpa only [ContinuousLinearEquiv.apply_symm_apply] using
      selfLayer_ae z hz ha c ((selfLayer z hz ha).symm q)
  · intro f hf
    apply (selfLayer z hz ha).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact trace_ext ((selfLayer_ae z hz ha c f).trans hf.symm)

end FPW.CircleSelf
