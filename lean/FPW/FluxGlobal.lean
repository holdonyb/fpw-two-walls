import FPW.FluxInfinity
import FPW.FluxRadial
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Vanishing of the far-field pattern from annular flux tests

The imaginary radial flux is tested against a nonnegative compactly
supported weight. Uniform convergence on just that annulus controls the
integral error. Continuity gives a pointwise conclusion on every ray.
-/

noncomputable section
namespace FPW.Flow

open Set MeasureTheory Filter Metric
open scoped Topology Real

variable {w : ℂ → ℝ} {k : ℝ} {u F : Field}

private theorem direction_mem {x : ℂ} (hx : x ≠ 0) :
    ‖x‖⁻¹ • x ∈ sphere (0 : ℂ) 1 := by
  rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- The value of the directional factor at the origin is immaterial. -/
theorem weighted_pattern_continuous (k : ℝ) (hw : Continuous w)
    (hs : ∀ x, w x ≠ 0 → 1 ≤ ‖x‖)
    (hF : ContinuousOn F (sphere (0 : ℂ) 1)) :
    Continuous (fun x : ℂ => w x * (k * ‖F (‖x‖⁻¹ • x)‖^2)) := by
  have hd : ContinuousOn (fun x : ℂ => ‖x‖⁻¹ • x) ({0} : Set ℂ)ᶜ := by
    apply ContinuousOn.smul _ continuousOn_id
    exact continuous_norm.continuousOn.inv₀ (fun _ hx => norm_ne_zero_iff.mpr hx)
  have hc := hF.comp hd (fun _ hx => direction_mem hx)
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) zero_lt_one] with y hy
    have hy' : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
    have hz : w y = 0 := by_contra fun hn => hy'.not_ge (hs y hn)
    rw [hz, zero_mul]
  · have h := hc.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds hx)
    exact hw.continuousAt.mul (continuousAt_const.mul (h.norm.pow 2))

/-- Estimate the integral of the limit for an arbitrary nonnegative test.
The bound applies to one chosen radius, allowing all large-radius thresholds
to depend on the tolerance. -/
theorem weighted_integral_control {f g : ℂ → ℝ} {ε : ℝ}
    (hw : Integrable w) (hn : ∀ x, 0 ≤ w x)
    (hf : Integrable (fun x => w x * f x)) (hg : Integrable (fun x => w x * g x))
    (hz : (∫ x, w x * f x) = 0)
    (he : ∀ x, w x ≠ 0 → |f x - g x| ≤ ε) :
    ‖∫ x, w x * g x‖ ≤ ε * ∫ x, w x := by
  have hm : ∀ x, ‖w x * g x - w x * f x‖ ≤ ε * w x := by
    intro x
    by_cases hx : w x = 0
    · simp [hx]
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg (hn x), Real.norm_eq_abs, abs_sub_comm,
      mul_comm ε]
    exact mul_le_mul_of_nonneg_left (he x hx) (hn x)
  have h := norm_integral_le_of_norm_le (hw.const_mul ε) (Eventually.of_forall hm)
  rwa [integral_sub hg hf, hz, sub_zero, integral_const_mul] at h

theorem weighted_integral_zero {f : ℝ → ℂ → ℝ} {g : ℂ → ℝ}
    (hw : Integrable w) (hn : ∀ x, 0 ≤ w x)
    (hg : Integrable (fun x => w x * g x))
    (hf : ∀ᶠ R in atTop, Integrable (fun x => w x * f R x))
    (hz : ∀ᶠ R in atTop, (∫ x, w x * f R x) = 0)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop, ∀ x, w x ≠ 0 → |f R x - g x| ≤ ε) :
    (∫ x, w x * g x) = 0 := by
  by_contra hne
  let J := ‖∫ x, w x * g x‖
  let W := ∫ x, w x
  have hJ : 0 < J := norm_pos_iff.mpr hne
  have hW : 0 ≤ W := integral_nonneg hn
  have hd : 0 < W + 1 := by positivity
  let ε := J / (W + 1)
  have hε : 0 < ε := div_pos hJ hd
  obtain ⟨R, hR, hR', hR''⟩ := (hf.and (hz.and (he ε hε))).exists
  have h : J ≤ ε * W := weighted_integral_control hw hn hR hg hR' hR''
  have hj : ε * (W + 1) = J := div_mul_cancel₀ _ hd.ne'
  linarith

/-- A compactly weighted limit is continuous and nonnegative on the plane.
One point of positive weight on each ray suffices to determine the pattern. -/
theorem weighted_pattern_zero (hk : 0 < k) (hw : Continuous w)
    (hc : HasCompactSupport w) (hn : ∀ x, 0 ≤ w x)
    (hs : ∀ x, w x ≠ 0 → 1 ≤ ‖x‖)
    (hp : ∀ e : ℂ, ‖e‖ = 1 → ∃ r : ℝ, 0 < r ∧ 0 < w (r • e))
    (hF : ContinuousOn F (sphere (0 : ℂ) 1))
    (hz : (∫ x, w x * (k * ‖F (‖x‖⁻¹ • x)‖^2)) = 0) :
    ∀ e : ℂ, ‖e‖ = 1 → F e = 0 := by
  let g := fun x : ℂ => k * ‖F (‖x‖⁻¹ • x)‖^2
  have hcont : Continuous (fun x => w x * g x) := weighted_pattern_continuous k hw hs hF
  have hint := hcont.integrable_of_hasCompactSupport (μ := volume) (hc.mul_right (f' := g))
  have hpos : 0 ≤ (fun x => w x * g x) :=
    fun x => mul_nonneg (hn x) (mul_nonneg hk.le (sq_nonneg _))
  have heq := Measure.eq_of_ae_eq ((integral_eq_zero_iff_of_nonneg hpos hint).mp hz)
    hcont continuous_const
  intro e he
  obtain ⟨r, hr, hrw⟩ := hp e he
  have hx : w (r • e) * (k * ‖F (‖r • e‖⁻¹ • (r • e))‖^2) = 0 := congrFun heq _
  rw [norm_smul, he, mul_one, Real.norm_of_nonneg hr.le, inv_smul_smul₀ hr.ne'] at hx
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hrw.ne')).resolve_left hk.ne'))

/-- Global measurability uses only the coordinate derivatives. Differentiability
on the obstacle or on its boundary is not required. -/
theorem radial_flux_measurable (hu : Continuous u) (R : ℝ) :
    Measurable (fun x : ℂ => (star (u (R • x)) * fderiv ℝ u (R • x) (R • x)).im) := by
  have hd : Measurable (fun z : ℂ => fderiv ℝ u z z) := by
    have he : (fun z : ℂ => fderiv ℝ u z z) = fun z : ℂ =>
        z.re • fderiv ℝ u z 1 + z.im • fderiv ℝ u z Complex.I := by
      funext z
      rw [← map_smul, ← map_smul, ← map_add, Complex.real_smul, Complex.real_smul, mul_one,
        Complex.re_add_im]
    rw [he]
    exact (Complex.continuous_re.measurable.smul (measurable_fderiv_apply_const ℝ u 1)).add
      (Complex.continuous_im.measurable.smul (measurable_fderiv_apply_const ℝ u Complex.I))
  have h : Measurable (fun z : ℂ => (star (u z) * fderiv ℝ u z z).im) :=
    Complex.continuous_im.measurable.comp (hu.star.measurable.mul hd)
  exact h.comp (continuous_const.smul continuous_id).measurable

/-- Angular flux tested on any compact nonnegative weight that meets every
ray and vanishes outside the radial band of the uniform estimate. -/
theorem zero_pattern_of_uniform (hk : 0 < k) (hw : Continuous w)
    (hc : HasCompactSupport w) (hn : ∀ x, 0 ≤ w x)
    (hs : ∀ x, w x ≠ 0 → 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2)
    (hp : ∀ e : ℂ, ‖e‖ = 1 → ∃ r : ℝ, 0 < r ∧ 0 < w (r • e))
    (hF : ContinuousOn F (sphere (0 : ℂ) 1)) {f : ℝ → ℂ → ℝ}
    (hf : ∀ᶠ R in atTop, Integrable (fun x => w x * f R x))
    (hz : ∀ᶠ R in atTop, (∫ x, w x * f R x) = 0)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop, ∀ x : ℂ, 1 ≤ ‖x‖ → ‖x‖ ≤ 2 →
      |f R x - k * ‖F (‖x‖⁻¹ • x)‖^2| ≤ ε) :
    ∀ e : ℂ, ‖e‖ = 1 → F e = 0 := by
  have hs' (x : ℂ) (hx : w x ≠ 0) := (hs x hx).1
  have hcont := weighted_pattern_continuous k hw hs' hF
  apply weighted_pattern_zero hk hw hc hn hs' hp hF
  refine weighted_integral_zero (hw.integrable_of_hasCompactSupport hc) hn
    (hcont.integrable_of_hasCompactSupport
      (hc.mul_right (f' := fun x => k * ‖F (‖x‖⁻¹ • x)‖^2))) hf hz ?_
  intro ε hε
  filter_upwards [he ε hε] with R hR x hx
  exact hR x (hs x hx).1 (hs x hx).2

/-- For the physical flux, measurability and the uniform approximation
already imply eventual integrability of the products. -/
theorem eventually_radial_flux_integrable (hk : 0 < k) (hu : Continuous u)
    (hfar : FarExpansion k u F) (hout : Sommerfeld k u)
    (hw : Continuous w) (hc : HasCompactSupport w)
    (hs : ∀ x, w x ≠ 0 → 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2) :
    ∀ᶠ R : ℝ in atTop, Integrable (fun x : ℂ =>
      w x * (star (u (R • x)) * fderiv ℝ u (R • x) (R • x)).im) := by
  obtain ⟨B, _, hB⟩ := far_bounded hu hfar
  filter_upwards [flux_infinity_eventually hu hfar hout 1 zero_lt_one] with R hR
  let f := fun x : ℂ => (star (u (R • x)) * fderiv ℝ u (R • x) (R • x)).im
  refine ((hw.integrable_of_hasCompactSupport hc).norm.mul_const (1 + k * B^2)).mono'
    ((hw.measurable.mul (radial_flux_measurable hu R)).aestronglyMeasurable) ?_
  refine Eventually.of_forall fun x => ?_
  change ‖w x * f x‖ ≤ ‖w x‖ * (1 + k * B^2)
  by_cases hx : w x = 0
  · simp [hx]
  obtain ⟨hl, hr⟩ := hs x hx
  have hne : x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hl)
  have hdir : ‖‖x‖⁻¹ • x‖ = 1 := by
    simpa only [mem_sphere, dist_zero_right] using direction_mem hne
  have hcmp := hB _ hdir
  have hdiff := hR x hl hr
  let t := k * ‖F (‖x‖⁻¹ • x)‖^2
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_le_norm_sub_add (f x) t).trans ?_) (norm_nonneg _)
  apply add_le_add
  · rw [Real.norm_eq_abs]
    exact hdiff
  · rw [Real.norm_of_nonneg (show 0 ≤ t from mul_nonneg hk.le (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hcmp 2) hk.le

theorem positive_on_every_ray
    (hp : ∀ x : ℂ, ‖x‖^2 = 3/2 → 0 < w x) :
    ∀ e : ℂ, ‖e‖ = 1 → ∃ r : ℝ, 0 < r ∧ 0 < w (r • e) := by
  intro e he
  refine ⟨√(3/2), by positivity, hp _ ?_⟩
  rw [norm_smul, he, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by norm_num)]

/-- The band on which positivity is needed lies strictly inside the
band on which convergence is assumed. -/
theorem zero_pattern_of_annulus (hk : 0 < k) (hw : Continuous w)
    (hc : HasCompactSupport w) (hn : ∀ x, 0 ≤ w x)
    (hs : ∀ x, ‖x‖ < 1 ∨ 2 < ‖x‖ → w x = 0)
    (hp : ∀ x, 1 < ‖x‖^2 → ‖x‖^2 < 2 → 0 < w x)
    (hF : ContinuousOn F (sphere (0 : ℂ) 1)) {f : ℝ → ℂ → ℝ}
    (hf : ∀ᶠ R in atTop, Integrable (fun x => w x * f R x))
    (hz : ∀ᶠ R in atTop, (∫ x, w x * f R x) = 0)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop, ∀ x : ℂ, 1 ≤ ‖x‖ → ‖x‖ ≤ 2 →
      |f R x - k * ‖F (‖x‖⁻¹ • x)‖^2| ≤ ε) :
    ∀ e : ℂ, ‖e‖ = 1 → F e = 0 := by
  refine zero_pattern_of_uniform hk hw hc hn ?_ ?_ hF hf hz he
  · intro x hx
    exact ⟨le_of_not_gt (fun h => hx (hs x (.inl h))),
      le_of_not_gt (fun h => hx (hs x (.inr h)))⟩
  · exact positive_on_every_ray (fun x h => hp x (by linarith) (by linarith))

theorem zero_pattern_of_weight (hk : 0 < k) (hu : Continuous u)
    (hfar : FarExpansion k u F) (hout : Sommerfeld k u)
    (hw : Continuous w) (hc : HasCompactSupport w) (hn : ∀ x, 0 ≤ w x)
    (hs : tsupport w ⊆ {x : ℂ | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2})
    (hp : ∀ x : ℂ, ‖x‖^2 = 3/2 → 0 < w x)
    (hzero : ∀ᶠ R : ℝ in atTop,
      (∫ x : ℂ, w x * (star (u (R • x)) * fderiv ℝ u (R • x) (R • x)).im) = 0) :
    ∀ e : ℂ, ‖e‖ = 1 → F e = 0 := by
  have hb (x : ℂ) (hx : w x ≠ 0) : 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 :=
    hs (subset_tsupport w hx)
  let f := fun (R : ℝ) (x : ℂ) => (star (u (R • x)) * fderiv ℝ u (R • x) (R • x)).im
  exact zero_pattern_of_uniform (f := f) hk hw hc hn hb (positive_on_every_ray hp)
    (far_continuous hu hfar) (eventually_radial_flux_integrable hk hu hfar hout hw hc hb)
    hzero (flux_infinity_eventually hu hfar hout)

/-- The actual compact radial test. No assumptions about integrability
of a derivative inside the obstacle or about support of the pattern at
points away from the unit circle enter this conclusion. -/
theorem zero_pattern (hk : 0 < k) (hu : Continuous u)
    (hfar : FarExpansion k u F) (hout : Sommerfeld k u)
    (hzero : ∀ᶠ R : ℝ in atTop,
      (∫ x : ℂ, weight x * (star (u (R • x)) * fderiv ℝ u (R • x) (R • x)).im) = 0) :
    ∀ e : ℂ, ‖e‖ = 1 → F e = 0 :=
  zero_pattern_of_weight hk hu hfar hout weight_continuous weight_compact weight_nonneg
    weight_tsupport (fun _ hx => weight_pos hx) hzero

/-- Before the change of variables the radial test has the opposite
sign. Vanishing is preserved by the change of variables. -/
theorem zero_pattern_of_radial (hk : 0 < k) (hu : Continuous u)
    (hfar : FarExpansion k u F) (hout : Sommerfeld k u)
    (hzero : ∀ᶠ R : ℝ in atTop, (∫ x : ℂ, (pair u (radial R) x).im) = 0) :
    ∀ e : ℂ, ‖e‖ = 1 → F e = 0 := by
  apply zero_pattern hk hu hfar hout
  filter_upwards [eventually_gt_atTop (0 : ℝ), hzero] with R hR hz
  exact weighted_zero u hR hz

end FPW.Flow
