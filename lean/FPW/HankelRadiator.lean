import FPW.LayerRadiation
import FPW.Hankel
import FPW.LogCircle
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

noncomputable section
namespace FPW
open Set Filter Topology MeasureTheory AddCircle
open scoped Real ENNReal

local instance : Fact (0 < (2 : ℝ) * π) := ⟨by positivity⟩

def diskSource (c : ℂ) (a : ℝ) (t : LogTheta) : ℂ :=
  c + (a : ℂ) * fourier 1 t

theorem diskSource_continuous (c : ℂ) (a : ℝ) : Continuous (diskSource c a) :=
  continuous_const.add (continuous_const.mul (fourier 1).continuous)

theorem diskSource_layer (c : ℂ) (a : ℝ) {ρ : LogTheta → ℂ}
    (hρ : MemLp ρ 2 logCircleMeasure) : LayerSource logCircleMeasure (diskSource c a) ρ :=
  ⟨(diskSource_continuous c a).measurable,
    (isCompact_range (diskSource_continuous c a)).isBounded, hρ.integrable (by norm_num)⟩

namespace Hankel

private theorem rawDD_continuous {r : ℝ} (hr : 0 < r) : ContinuousAt rawDD r := by
  have h₀ := (wave_hasDerivAt r).continuousAt
  have h₁ := (moment_hasDerivAt 0 hr).continuousAt
  have h₂ := (moment_hasDerivAt 1 hr).continuousAt
  have h₃ := (moment_hasDerivAt 2 hr).continuousAt
  unfold rawDD
  fun_prop

private theorem raw_deriv_deriv {r : ℝ} (hr : 0 < r) :
    deriv (deriv raw) r = rawDD r := by
  have he : deriv raw =ᶠ[𝓝 r] rawD :=
    eventually_of_mem (isOpen_Ioi.mem_nhds hr) (fun _ hu => (raw_hasDerivAt hu).deriv)
  exact he.deriv_eq.trans (rawD_hasDerivAt hr).deriv

theorem raw_smooth : ContDiffOn ℝ 2 raw (Ioi 0) := by
  rw [← one_add_one_eq_two, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun _ hr => (raw_hasDerivAt hr).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  suffices h : ContDiffOn ℝ 1 rawD (Ioi 0) from h.congr fun _ hr => (raw_hasDerivAt hr).deriv
  rw [← zero_add (1 : WithTop ℕ∞), contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun _ hr => (rawD_hasDerivAt hr).differentiableAt.differentiableWithinAt, by simp,
    contDiffOn_zero.mpr ?_⟩
  have hc : ContinuousOn rawDD (Ioi 0) := fun _ hr => (rawDD_continuous hr).continuousWithinAt
  exact hc.congr fun _ hr => (rawD_hasDerivAt hr).deriv

theorem raw_radialData : RadialData raw (Real.sqrt π : ℂ) := by
  refine ⟨raw_smooth, ?_, ?_⟩
  · intro r hr
    rw [raw_deriv_deriv hr, (raw_hasDerivAt hr).deriv]
    have hne := Complex.ofReal_ne_zero.mpr hr.ne'
    field_simp
    linear_combination raw_ode hr
  · refine ⟨Real.sqrt π, 1, by positivity, one_pos, fun r hr => ?_⟩
    have hr0 := zero_lt_one.trans_le hr
    have he : (Real.sqrt π : ℂ) * layerPhase r / (Real.sqrt r : ℂ) =
        wave r * ((Real.sqrt π / Real.sqrt r : ℝ) : ℂ) := by
      unfold layerPhase wave
      rw [mul_comm Complex.I, Complex.ofReal_div]
      ring
    rw [he, (raw_hasDerivAt hr0).deriv]
    constructor
    · refine (raw_far hr0).trans ?_
      rw [div_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by
        nlinarith [mul_pos hr0 (Real.sqrt_pos.2 hr0)])
    · refine (raw_radiation hr0).trans ?_
      rw [div_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by
        nlinarith [mul_pos hr0 (Real.sqrt_pos.2 hr0)])

end Hankel

theorem logCircle_measure_singleton (u : LogTheta) : logCircleMeasure {u} = 0 := by
  have h := AddCircle.volume_closedBall (2 * π) (x := u) 0
  rw [Metric.closedBall_zero, mul_zero, min_eq_right (by positivity),
    ENNReal.ofReal_zero, AddCircle.volume_eq_smul_haarAddCircle, Measure.smul_apply,
    smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

theorem logCircle_ae_ne (u : LogTheta) : ∀ᵐ t ∂logCircleMeasure, t ≠ u := by
  rw [ae_iff]
  simpa using logCircle_measure_singleton u

theorem RadialData.const_mul {H : ℝ → ℂ} {γ : ℂ} (h : RadialData H γ) (z : ℂ) :
    RadialData (fun t => z * H t) (z * γ) := by
  have hd : deriv (fun t => z * H t) = fun t => z * deriv H t := by
    funext
    rw [deriv_const_mul_field]
  refine ⟨contDiffOn_const.mul h.smooth, ?_, ?_⟩
  · intro t ht
    rw [hd, deriv_const_mul_field]
    linear_combination z * h.ode t ht
  · obtain ⟨C, R, hC, hR, hh⟩ := h.far
    refine ⟨‖z‖*C+1, R, by positivity, hR, fun t ht => ?_⟩
    have ht0 := hR.trans_le ht
    have hbound {x : ℂ} (hx : ‖x‖ ≤ C / (t * Real.sqrt t)) :
        ‖z * x‖ ≤ (‖z‖ * C + 1) / (t * Real.sqrt t) := by
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans ?_
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    rw [hd, mul_assoc z γ, mul_div_assoc, ← mul_sub, mul_left_comm Complex.I z, ← mul_sub]
    exact ⟨hbound (hh t ht).1, hbound (hh t ht).2⟩

theorem hankel0_radialData : RadialData hankel0 hankelGamma := by
  convert Hankel.raw_radialData.const_mul Hankel.beta⁻¹ using 1
  · funext r
    rw [hankel0, div_eq_inv_mul]
  · rw [hankelGamma, div_eq_inv_mul]

namespace Hankel

private theorem flux_norm_small {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ‖flux r‖ ≤ ‖flux 1‖ + Real.sqrt π := by
  have hb : ∀ x ∈ Icc r 1, ‖deriv flux x‖ ≤ Real.sqrt π := by
    intro x hx
    have hx0 := hr.trans_le hx.1
    rw [(flux_hasDerivAt hx0).deriv, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hx0]
    refine (mul_le_mul_of_nonneg_left (raw_norm hx0) hx0.le).trans ?_
    have hs : x ≤ Real.sqrt x := by
      nlinarith [Real.sq_sqrt hx0.le, Real.sqrt_nonneg x, mul_le_mul_of_nonneg_left hx.2 hx0.le]
    rw [← mul_div_assoc, div_le_iff₀ (Real.sqrt_pos.2 hx0), mul_comm x]
    exact mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
  have h := (convex_Icc r 1).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (flux_hasDerivAt (hr.trans_le hx.1)).differentiableAt)
    hb (right_mem_Icc.mpr hr1) (left_mem_Icc.mpr hr1)
  rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hr1)] at h
  nlinarith [norm_sub_norm_le (flux r) (flux 1), mul_nonneg (Real.sqrt_nonneg π) hr.le]

private theorem raw_log_bound {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ‖raw r‖ ≤ ‖raw 1‖ + (‖flux 1‖ + Real.sqrt π) * (-Real.log r) := by
  have hder (t : ℝ) : HasDerivAt (fun u => raw (Real.exp u)) (flux (Real.exp t)) t := by
    simpa only [Function.comp_def, flux, Complex.real_smul] using!
      (raw_hasDerivAt (Real.exp_pos t)).scomp t (Real.hasDerivAt_exp t)
  have hl := Real.log_nonpos hr.le hr1
  have hb : ∀ t ∈ Icc (Real.log r) 0, ‖deriv (fun u => raw (Real.exp u)) t‖ ≤
      ‖flux 1‖ + Real.sqrt π := by
    intro t ht
    rw [(hder t).deriv]
    exact flux_norm_small (Real.exp_pos t) (Real.exp_le_one_iff.mpr ht.2)
  have h := (convex_Icc (Real.log r) 0).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (hder t).differentiableAt) hb (right_mem_Icc.mpr hl) (left_mem_Icc.mpr hl)
  rw [Real.exp_log hr, Real.exp_zero, sub_zero, Real.norm_eq_abs, abs_of_nonpos hl] at h
  linarith [norm_sub_norm_le (raw r) (raw 1)]

def radialSize : ℝ := ‖raw 1‖ + Real.sqrt π + 4 * (‖flux 1‖ + Real.sqrt π)

theorem raw_norm_sq {r : ℝ} (hr : 0 < r) :
    ‖raw r‖^2 ≤ radialSize^2 * (1 + (Real.sqrt r)⁻¹) := by
  have hp : 0 < radialSize := by unfold radialSize; positivity
  have hs := Real.sqrt_pos.2 hr
  rcases le_total r 1 with hr1 | hr1
  · have hq := Real.sqrt_pos.2 hs
    have hsmall : Real.sqrt (Real.sqrt r) ≤ 1 :=
      Real.sqrt_le_one.mpr (Real.sqrt_le_one.mpr hr1)
    have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hq)
    rw [Real.log_inv, Real.log_sqrt hs.le, Real.log_sqrt hr.le] at hl
    have hi : 1 ≤ (Real.sqrt (Real.sqrt r))⁻¹ := one_le_inv₀ hq |>.mpr hsmall
    have hbound : ‖raw r‖ ≤ radialSize * (Real.sqrt (Real.sqrt r))⁻¹ := by
      refine (raw_log_bound hr hr1).trans ?_
      have hlog : -Real.log r ≤ 4 * (Real.sqrt (Real.sqrt r))⁻¹ := by linarith
      have h₁ := mul_le_mul_of_nonneg_left hlog
        (show 0 ≤ ‖flux 1‖ + Real.sqrt π by positivity)
      have h₂ := mul_le_mul_of_nonneg_left hi (norm_nonneg (raw 1))
      unfold radialSize
      nlinarith only [h₁, h₂, mul_nonneg (Real.sqrt_nonneg π) (inv_nonneg.mpr hq.le)]
    refine (pow_le_pow_left₀ (norm_nonneg _) hbound 2).trans ?_
    rw [mul_pow, inv_pow, Real.sq_sqrt hs.le]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (sq_nonneg _)
  · have hbound : ‖raw r‖ ≤ radialSize := by
      refine (raw_norm hr).trans ((div_le_self (Real.sqrt_nonneg _)
        (Real.one_le_sqrt.mpr hr1)).trans ?_)
      unfold radialSize
      linarith [norm_nonneg (raw 1), norm_nonneg (flux 1), Real.sqrt_nonneg π]
    exact (pow_le_pow_left₀ (norm_nonneg _) hbound 2).trans
      (le_mul_of_one_le_right (sq_nonneg _) (le_add_of_nonneg_right (by positivity)))

end Hankel

def chordWeight (t : LogTheta) : ℝ :=
  (Real.sqrt ‖fourier 1 t - 1‖)⁻¹

theorem chordWeight_nonneg (t : LogTheta) : 0 ≤ chordWeight t :=
  inv_nonneg.mpr (Real.sqrt_nonneg _)

private theorem chordWeight_meas : Measurable chordWeight := by
  unfold chordWeight
  exact (((fourier 1).continuous.sub continuous_const).norm.sqrt.measurable).inv

private theorem invSqrt_abs_int (a b : ℝ) :
    IntervalIntegrable (fun x => (Real.sqrt |x|)⁻¹) volume a b := by
  apply intervalIntegrable_of_even (by intro x; simp)
  intro x hx
  have hi : IntervalIntegrable (fun y : ℝ => y ^ (-(1/2:ℝ))) volume 0 x :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le] at hi ⊢
  apply hi.congr_fun _ measurableSet_Ioc
  intro y hy
  dsimp only
  rw [abs_of_pos hy.1, Real.sqrt_eq_rpow, Real.rpow_neg hy.1.le]

private theorem chord_lower {x : ℝ} (hx : x ∈ Ioc (-π) π) :
    (2 / π) * |x| ≤ ‖fourier 1 (x : LogTheta) - 1‖ := by
  have he : fourier 1 (x : LogTheta) = Complex.exp (Complex.I * (x : ℂ)) := by
    rw [fourier_one, AddCircle.toCircle_apply_mk, div_self (by positivity : 2 * π ≠ 0), one_mul]
    rw [Circle.coe_exp, mul_comm]
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
  rcases le_total 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0]
    have h := Real.mul_le_sin (x := x/2) (by linarith) (by linarith [hx.2])
    exact le_trans (by linarith : _ ≤ 2 * Real.sin (x/2)) (le_abs_self _)
  · rw [abs_of_nonpos hx0]
    have h := Real.sin_le_mul (x := x/2) (by linarith [hx.1]) (by linarith)
    exact le_trans (by linarith : _ ≤ -(2 * Real.sin (x/2))) (neg_le_abs _)

theorem chordWeight_int : Integrable chordWeight logCircleMeasure := by
  unfold logCircleMeasure
  rw [← integrable_smul_measure (c := ENNReal.ofReal (2 * π))
    (by positivity) ENNReal.ofReal_ne_top, ← AddCircle.volume_eq_smul_haarAddCircle]
  have hm := AddCircle.measurePreserving_mk (2 * π) (-π)
  rw [show -π + 2*π = π by ring] at hm
  rw [← hm.integrable_comp chordWeight_meas.aestronglyMeasurable]
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos] :
    -π ≤ π)).mp (invSqrt_abs_int (-π) π)
  refine (hi.const_mul (Real.sqrt (2/π))⁻¹).mono'
    ((chordWeight_meas.comp hm.measurable).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  change ‖chordWeight (x : LogTheta)‖ ≤ _
  rw [Real.norm_of_nonneg (chordWeight_nonneg _)]
  by_cases hx0 : x = 0
  · subst x
    simp [chordWeight]
  have h := Real.sqrt_le_sqrt (chord_lower hx)
  have hp : 0 < (2/π)*|x| := by positivity
  have hv := one_div_le_one_div_of_le (Real.sqrt_pos.2 hp) h
  rw [one_div, one_div, Real.sqrt_mul (by positivity : 0 ≤ 2/π), mul_inv] at hv
  exact hv


theorem fourier_one_injective : Function.Injective (fourier 1 : C(LogTheta, ℂ)) := by
  intro t u ht
  rw [fourier_one, fourier_one] at ht
  have he : t.toCircle = u.toCircle := Subtype.ext ht
  apply (AddCircle.homeomorphCircle (by positivity : 2 * π ≠ 0)).injective
  simpa only [AddCircle.homeomorphCircle_apply] using he

theorem diskSource_injective (c : ℂ) {a : ℝ} (ha : 0 < a) :
    Function.Injective (diskSource c a) := by
  intro t u h
  exact fourier_one_injective
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ha.ne') (add_left_cancel h))

theorem diskSource_chord (c : ℂ) {a : ℝ} (ha : 0 < a) (u t : LogTheta) :
    ‖diskSource c a u - diskSource c a t‖ = a * ‖fourier 1 (u-t) - 1‖ := by
  have he : fourier 1 (u-t) * fourier 1 t = fourier 1 u := by
    rw [fourier_apply, fourier_apply, fourier_apply, ← Circle.coe_mul,
      ← toCircle_add, ← smul_add, sub_add_cancel]
  have hn : ‖fourier 1 u - fourier 1 t‖ = ‖fourier 1 (u-t) - 1‖ := by
    calc
      _ = ‖(fourier 1 (u-t) - 1) * fourier 1 t‖ := by rw [sub_mul, one_mul, he]
      _ = _ := by rw [norm_mul, show ‖fourier 1 t‖ = 1 from Circle.norm_coe _, mul_one]
  unfold diskSource
  rw [add_sub_add_left_eq_sub, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg ha.le, hn]

private theorem disk_nearest (x c : ℂ) {a : ℝ} (ha : 0 < a) :
    ∃ u : LogTheta, ∀ t, t ≠ u →
      0 < ‖fourier 1 (u-t) - 1‖ ∧
      (a/2) * ‖fourier 1 (u-t) - 1‖ ≤ ‖x - diskSource c a t‖ := by
  obtain ⟨u, _, hu⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (continuous_const.sub (diskSource_continuous c a) |>.norm.continuousOn :
      ContinuousOn (fun v => ‖x - diskSource c a v‖) Set.univ)
  refine ⟨u, fun t ht => ?_⟩
  have he := diskSource_chord c ha u t
  have hpos : 0 < ‖diskSource c a u - diskSource c a t‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (fun hh => ht (diskSource_injective c ha hh).symm))
  have hm : ‖x - diskSource c a u‖ ≤ ‖x - diskSource c a t‖ := hu (Set.mem_univ t)
  have hv := norm_sub_le (x - diskSource c a t) (x - diskSource c a u)
  rw [sub_sub_sub_cancel_left] at hv
  rw [he] at hpos hv
  refine ⟨pos_of_mul_pos_right hpos ha.le, ?_⟩
  linarith

private theorem diskSource_ae_sep (x c : ℂ) {a : ℝ} (ha : 0 < a) :
    ∀ᵐ t ∂logCircleMeasure, 0 < ‖x - diskSource c a t‖ := by
  obtain ⟨u, hu⟩ := disk_nearest x c ha
  filter_upwards [logCircle_ae_ne u] with t ht
  exact lt_of_lt_of_le (mul_pos (by positivity) (hu t ht).1) (hu t ht).2

private theorem Hankel.raw_disk_meas (x c : ℂ) (a : ℝ) :
    Measurable (fun t => raw ‖x - diskSource c a t‖) :=
  (measurable_of_continuousOn_compl_singleton 0
    raw_radialData.kernel_smooth.continuousOn).comp
      ((continuous_const.sub (diskSource_continuous c a)).measurable)

/-- A global L² bound with the same constant for all observation points, on or off the disk. -/
theorem Hankel.raw_disk_bound (c : ℂ) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧
      (∀ x : ℂ, Integrable (fun t => ‖raw ‖x - diskSource c a t‖‖^2) logCircleMeasure) ∧
      ∀ x : ℂ, (∫ t, ‖raw ‖x - diskSource c a t‖‖^2 ∂logCircleMeasure) ≤ C := by
  let W := ∫ t, chordWeight t ∂logCircleMeasure
  let A := (Real.sqrt (a/2))⁻¹
  let major (u t : LogTheta) := radialSize^2 * (1 + A * chordWeight (u-t))
  have hA : 0 < A := by unfold A; positivity
  have hW : 0 ≤ W := integral_nonneg chordWeight_nonneg
  have hi (u : LogTheta) : Integrable (major u) logCircleMeasure :=
    ((integrable_const _).add ((chordWeight_int.comp_sub_left u).const_mul A)).const_mul _
  have hb (x : ℂ) : ∃ u, ∀ᵐ t ∂logCircleMeasure,
      ‖raw ‖x - diskSource c a t‖‖^2 ≤ major u t := by
    obtain ⟨u, hu⟩ := disk_nearest x c ha
    refine ⟨u, ?_⟩
    filter_upwards [logCircle_ae_ne u, diskSource_ae_sep x c ha] with t ht hp
    refine (raw_norm_sq hp).trans (mul_le_mul_of_nonneg_left
      (add_le_add_right ?_ _) (sq_nonneg _))
    have hv := one_div_le_one_div_of_le
      (Real.sqrt_pos.2 (mul_pos (by positivity) (hu t ht).1)) (Real.sqrt_le_sqrt (hu t ht).2)
    rw [one_div, one_div, Real.sqrt_mul (by positivity : 0 ≤ a/2), mul_inv] at hv
    exact hv
  have hk (x : ℂ) : Integrable (fun t => ‖raw ‖x - diskSource c a t‖‖^2) logCircleMeasure := by
    obtain ⟨u, hu⟩ := hb x
    apply (hi u).mono' ((raw_disk_meas x c a).norm.pow_const 2).aestronglyMeasurable
    filter_upwards [hu] with t ht using (Real.norm_of_nonneg (sq_nonneg _)).le.trans ht
  refine ⟨radialSize^2 * (1 + A * W) + 1, by positivity, hk, fun x => ?_⟩
  obtain ⟨u, hu⟩ := hb x
  refine (integral_mono_ae (hk x) (hi u) hu).trans ?_
  unfold major
  rw [integral_const_mul,
    integral_add (integrable_const _) ((chordWeight_int.comp_sub_left u).const_mul A),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_sub_left_eq_self]
  exact le_add_of_nonneg_right zero_le_one

/-- Weak continuity of a family with uniformly bounded L² norm against a fixed square-integrable
density. The majorant only involves the fixed density, even when the kernel singularity moves. -/
theorem continuous_L2_pairing {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {ρ : A → ℂ} (hρ : MemLp ρ 2 μ) (k : ℂ → A → ℂ) (hm : ∀ x, Measurable (k x))
    {C : ℝ} (hC : 0 < C) (hi : ∀ x, Integrable (fun t => ‖k x t‖^2) μ)
    (hb : ∀ x, ∫ t, ‖k x t‖^2 ∂μ ≤ C)
    (hc : ∀ x, ∀ᵐ t ∂μ, ContinuousAt (fun y => k y t) x) :
    Continuous fun x => ∫ t, ρ t * k x t ∂μ := by
  have hpair (x : ℂ) : Integrable (fun t => ρ t * k x t) μ :=
    hρ.integrable_mul ((memLp_two_iff_integrable_sq_norm
      (hm x).aestronglyMeasurable).mpr (hi x))
  rw [continuous_iff_continuousAt]
  intro y
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε / (4 * C)
  have hη : 0 < η := by unfold η; positivity
  let f (x : ℂ) (t : A) := max 0
    (‖ρ t‖ * ‖k x t - k y t‖ - η * (‖k x t‖^2 + ‖k y t‖^2))
  have hf (x : ℂ) : AEStronglyMeasurable (f x) μ := by
    have hu := (hm x).aestronglyMeasurable (μ := μ)
    have hv := (hm y).aestronglyMeasurable (μ := μ)
    exact aestronglyMeasurable_const.sup
      ((hρ.aestronglyMeasurable.norm.mul (hu.sub hv).norm).sub
        (aestronglyMeasurable_const.mul ((hu.norm.pow 2).add (hv.norm.pow 2))))
  have hg (x : ℂ) : ∀ᵐ t ∂μ, ‖f x t‖ ≤ ‖ρ t‖^2 / (2*η) := by
    filter_upwards with t
    unfold f
    rw [Real.norm_of_nonneg (le_max_left _ _)]
    refine max_le (by positivity) ?_
    have hu (a : ℝ) : ‖ρ t‖ * a - η * a^2 ≤ ‖ρ t‖^2 / (4*η) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [sq_nonneg (‖ρ t‖ - 2*η*a)]
    have hv := mul_le_mul_of_nonneg_left (norm_sub_le (k x t) (k y t)) (norm_nonneg (ρ t))
    rw [show ‖ρ t‖^2 / (2*η) = 2 * (‖ρ t‖^2 / (4*η)) by ring]
    linarith only [hv, hu ‖k x t‖, hu ‖k y t‖]
  have hgi := ((memLp_two_iff_integrable_sq_norm hρ.aestronglyMeasurable).mp hρ).div_const (2*η)
  have hcont : ContinuousAt (fun x => ∫ t, f x t ∂μ) y := by
    apply continuousAt_of_dominated (F := f) (.of_forall hf) (.of_forall hg) hgi
    filter_upwards [hc y] with t ht
    unfold f
    fun_prop
  have hzero : (∫ t, f y t ∂μ) = 0 := by
    have he (t : A) : f y t = 0 := by
      unfold f
      rw [sub_self, norm_zero, mul_zero, zero_sub, max_eq_left (by
        exact neg_nonpos.mpr (by positivity))]
    simp_rw [he]
    exact integral_zero _ _
  have hev : ∀ᶠ x in 𝓝 y, (∫ t, f x t ∂μ) < ε/2 :=
    hcont.tendsto.eventually (gt_mem_nhds (show (∫ t, f y t ∂μ) < ε/2 by
      rw [hzero]; positivity))
  filter_upwards [hev] with x hx
  rw [dist_eq_norm, ← integral_sub (hpair x) (hpair y)]
  have hfi := hgi.mono' (hf x) (hg x)
  have hki := ((hi x).add (hi y)).const_mul η
  apply lt_of_le_of_lt (norm_integral_le_of_norm_le (hfi.add hki) ?_)
  · rw [integral_add' hfi hki, integral_const_mul, integral_add' (hi x) (hi y)]
    have hh := mul_le_mul_of_nonneg_left (add_le_add (hb x) (hb y)) hη.le
    rw [show η * (C+C) = ε / 2 by unfold η; field_simp; ring] at hh
    linarith
  · filter_upwards with t
    rw [← mul_sub, norm_mul]
    exact sub_le_iff_le_add.mp (le_max_right _ _)

theorem raw_disk_memLp (x c : ℂ) {a : ℝ} (ha : 0 < a) :
    MemLp (fun t => Hankel.raw ‖x - diskSource c a t‖) 2 logCircleMeasure := by
  obtain ⟨_, _, hi, _⟩ := Hankel.raw_disk_bound c ha
  exact (memLp_two_iff_integrable_sq_norm
    (Hankel.raw_disk_meas x c a).aestronglyMeasurable).mpr (hi x)

theorem hankel0_disk_memLp (x c : ℂ) {a : ℝ} (ha : 0 < a) :
    MemLp (fun t => hankel0 ‖x - diskSource c a t‖) 2 logCircleMeasure := by
  simp_rw [hankel0, div_eq_inv_mul]
  exact (raw_disk_memLp x c ha).const_mul _

/-- The physical single layer is continuous through the whole circle, for an arbitrary L²
density in the probability Haar parameter. No choice of the point value at radius zero enters. -/
theorem raw_disk_continuous (c : ℂ) {a : ℝ} (ha : 0 < a) {ρ : LogTheta → ℂ}
    (hρ : MemLp ρ 2 logCircleMeasure) :
    Continuous (layerField logCircleMeasure (diskSource c a) ρ Hankel.raw) := by
  obtain ⟨_, hC, hi, hb⟩ := Hankel.raw_disk_bound c ha
  refine continuous_L2_pairing hρ (fun x t => Hankel.raw ‖x - diskSource c a t‖)
    (fun x => Hankel.raw_disk_meas x c a) hC hi hb (fun x => ?_)
  filter_upwards [diskSource_ae_sep x c ha] with t ht
  have hcont : ContinuousAt (fun y : ℂ => ‖y - diskSource c a t‖) x := by fun_prop
  exact (Hankel.raw_hasDerivAt ht).continuousAt.comp (f := fun y : ℂ => ‖y - diskSource c a t‖) hcont

theorem const_raw_disk_continuous (z c : ℂ) {a : ℝ} (ha : 0 < a) {ρ : LogTheta → ℂ}
    (hρ : MemLp ρ 2 logCircleMeasure) :
    Continuous (layerField logCircleMeasure (diskSource c a) ρ (fun r => z * Hankel.raw r)) := by
  have he : layerField logCircleMeasure (diskSource c a) ρ (fun r => z * Hankel.raw r) =
      fun x => z * layerField logCircleMeasure (diskSource c a) ρ Hankel.raw x := by
    funext x
    unfold layerField
    simp_rw [mul_left_comm (ρ _) z, integral_const_mul]
  rw [he]
  exact continuous_const.mul (raw_disk_continuous c ha hρ)

theorem hankel0_disk_continuous (c : ℂ) {a : ℝ} (ha : 0 < a) {ρ : LogTheta → ℂ}
    (hρ : MemLp ρ 2 logCircleMeasure) :
    Continuous (layerField logCircleMeasure (diskSource c a) ρ hankel0) := by
  have he : hankel0 = fun r => Hankel.beta⁻¹ * Hankel.raw r := by
    funext r
    rw [hankel0, div_eq_inv_mul]
  rw [he]
  exact const_raw_disk_continuous _ c ha hρ

theorem diskSource_range_subset (c : ℂ) {a : ℝ} (ha : 0 < a) :
    range (diskSource c a) ⊆ closure (Metric.ball c a) := by
  rw [closure_ball c ha.ne']
  rintro _ ⟨t, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm, diskSource, add_sub_cancel_left, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg ha.le,
    show ‖fourier 1 t‖ = 1 from Circle.norm_coe _, mul_one]

theorem raw_disk_radiator (c : ℂ) {a : ℝ} (ha : 0 < a) {ρ : LogTheta → ℂ}
    (hρ : MemLp ρ 2 logCircleMeasure) :
    Radiator 1 (Metric.ball c a)
      (layerField logCircleMeasure (diskSource c a) ρ Hankel.raw)
      (layerFar logCircleMeasure (diskSource c a) ρ (Real.sqrt π : ℂ)) :=
  (diskSource_layer c a hρ).radiator_of_continuousOn Hankel.raw_radialData
    (diskSource_range_subset c ha) (raw_disk_continuous c ha hρ).continuousOn

theorem const_raw_disk_radiator (z c : ℂ) {a : ℝ} (ha : 0 < a) {ρ : LogTheta → ℂ}
    (hρ : MemLp ρ 2 logCircleMeasure) :
    Radiator 1 (Metric.ball c a)
      (layerField logCircleMeasure (diskSource c a) ρ (fun r => z * Hankel.raw r))
      (layerFar logCircleMeasure (diskSource c a) ρ (z * (Real.sqrt π : ℂ))) :=
  (diskSource_layer c a hρ).radiator_of_continuousOn (Hankel.raw_radialData.const_mul z)
    (diskSource_range_subset c ha) (const_raw_disk_continuous z c ha hρ).continuousOn

theorem hankel0_disk_radiator (c : ℂ) {a : ℝ} (ha : 0 < a) {ρ : LogTheta → ℂ}
    (hρ : MemLp ρ 2 logCircleMeasure) :
    Radiator 1 (Metric.ball c a)
      (layerField logCircleMeasure (diskSource c a) ρ hankel0)
      (layerFar logCircleMeasure (diskSource c a) ρ hankelGamma) :=
  (diskSource_layer c a hρ).radiator_of_continuousOn hankel0_radialData
    (diskSource_range_subset c ha) (hankel0_disk_continuous c ha hρ).continuousOn

/-- Finite superposition on the exterior of the union. Empty arrays are allowed. -/
theorem Radiator.fintype_sum {ι : Type*} [Fintype ι] {k : ℝ}
    {D : ι → Set ℂ} {s F : ι → Field} (hs : ∀ i, Radiator k (D i) (s i) (F i))
    (hb : ∀ i, Bornology.IsBounded (D i)) :
    Radiator k (⋃ i, D i) (fun x => ∑ i, s i x) (fun x => ∑ i, F i x) := by
  classical
  let E := ⋃ i, D i
  have hE : Bornology.IsBounded E := Bornology.isBounded_iUnion.mpr hb
  have hlocal (i : ι) : Radiator k E (s i) (F i) := by
    have hDE : D i ⊆ E := subset_iUnion D i
    exact ⟨(hs i).pde.mono (exterior_anti hDE), (hs i).trace.mono
      (compl_subset_compl.mpr hDE), (hs i).rad, (hs i).far⟩
  suffices hu : ∀ u : Finset ι, Radiator k E (∑ i ∈ u, s i) (∑ i ∈ u, F i) by
    convert hu Finset.univ using 1 <;> (funext x; rw [Finset.sum_apply])
  intro u
  induction u using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    refine ⟨Helmholtz.zero _ _, continuousOn_const, ?_, ?_⟩
    · intro ε hε
      refine ⟨1, one_pos, fun r _ e _ => ?_⟩
      simpa using hε
    · refine ⟨1, 1, one_pos, one_pos, fun r hr e _ => ?_⟩
      simp only [farTrace, Pi.zero_apply, mul_zero, sub_zero, norm_zero]
      exact div_nonneg zero_le_one (zero_le_one.trans hr)
  | @insert i u hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    simpa only [union_self] using (hlocal i).add ih hE hE

theorem disk_radiator_sum {ι : Type*} [Fintype ι] {c : ι → ℂ} {a : ι → ℝ}
    {ρ : ι → LogTheta → ℂ} {H : ℝ → ℂ} {γ : ℂ}
    (hs : ∀ i, Radiator 1 (Metric.ball (c i) (a i))
      (layerField logCircleMeasure (diskSource (c i) (a i)) (ρ i) H)
      (layerFar logCircleMeasure (diskSource (c i) (a i)) (ρ i) γ)) :
    Radiator 1 (⋃ i, Metric.ball (c i) (a i))
      (fun x => ∑ i, layerField logCircleMeasure (diskSource (c i) (a i)) (ρ i) H x)
      (fun e => ∑ i, layerFar logCircleMeasure (diskSource (c i) (a i)) (ρ i) γ e) :=
  Radiator.fintype_sum hs (fun _ => Metric.isBounded_ball)

theorem hankel0_disk_radiator_sum {ι : Type*} [Fintype ι] (c : ι → ℂ) {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) {ρ : ι → LogTheta → ℂ} (hρ : ∀ i, MemLp (ρ i) 2 logCircleMeasure) :
    Radiator 1 (⋃ i, Metric.ball (c i) (a i))
      (fun x => ∑ i, layerField logCircleMeasure (diskSource (c i) (a i)) (ρ i) hankel0 x)
      (fun e => ∑ i, layerFar logCircleMeasure (diskSource (c i) (a i)) (ρ i) hankelGamma e) :=
  disk_radiator_sum fun i => hankel0_disk_radiator (c i) (ha i) (hρ i)

theorem raw_disk_radiator_sum {ι : Type*} [Fintype ι] (c : ι → ℂ) {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) {ρ : ι → LogTheta → ℂ} (hρ : ∀ i, MemLp (ρ i) 2 logCircleMeasure) :
    Radiator 1 (⋃ i, Metric.ball (c i) (a i))
      (fun x => ∑ i, layerField logCircleMeasure (diskSource (c i) (a i)) (ρ i) Hankel.raw x)
      (fun e => ∑ i, layerFar logCircleMeasure (diskSource (c i) (a i)) (ρ i) (Real.sqrt π : ℂ) e) :=
  disk_radiator_sum fun i => raw_disk_radiator (c i) (ha i) (hρ i)

theorem const_raw_disk_radiator_sum {ι : Type*} [Fintype ι] (z : ℂ) (c : ι → ℂ) {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) {ρ : ι → LogTheta → ℂ} (hρ : ∀ i, MemLp (ρ i) 2 logCircleMeasure) :
    Radiator 1 (⋃ i, Metric.ball (c i) (a i))
      (fun x => ∑ i, layerField logCircleMeasure (diskSource (c i) (a i)) (ρ i)
        (fun r => z * Hankel.raw r) x)
      (fun e => ∑ i, layerFar logCircleMeasure (diskSource (c i) (a i)) (ρ i)
        (z * (Real.sqrt π : ℂ)) e) :=
  disk_radiator_sum fun i => const_raw_disk_radiator z (c i) (ha i) (hρ i)

theorem diskSource_mem_frontier (c : ℂ) {a : ℝ} (ha : 0 < a) (t : LogTheta) :
    diskSource c a t ∈ frontier (Metric.ball c a) := by
  rw [frontier_ball c ha.ne', Metric.mem_sphere, dist_eq_norm, diskSource, add_sub_cancel_left,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le,
    show ‖fourier 1 t‖ = 1 from Circle.norm_coe _, mul_one]

theorem diskSource_range (c : ℂ) {a : ℝ} (ha : 0 < a) :
    range (diskSource c a) = frontier (Metric.ball c a) := by
  refine Set.Subset.antisymm (Set.range_subset_iff.mpr (diskSource_mem_frontier c ha)) ?_
  rw [frontier_ball c ha.ne', ← abs_of_pos ha, ← range_circleMap]
  rintro _ ⟨t, rfl⟩
  refine ⟨(t : LogTheta), ?_⟩
  rw [diskSource, fourier_one, AddCircle.toCircle_apply_mk,
    div_self (by positivity : 2 * π ≠ 0), one_mul, Circle.coe_exp, circleMap, abs_of_pos ha]

/-- Convert a Haar-a.e. integral equation into the pointwise boundary condition. -/
theorem disk_wall_of_ae (c : ℂ) {a : ℝ} (ha : 0 < a) {u : ℂ → ℂ}
    (hc : ContinuousOn u (frontier (Metric.ball c a)))
    (he : ∀ᵐ t ∂logCircleMeasure, u (diskSource c a t) = 0) :
    ∀ x ∈ frontier (Metric.ball c a), u x = 0 := by
  have hm : Continuous (u ∘ diskSource c a) :=
    hc.comp_continuous (diskSource_continuous c a) (diskSource_mem_frontier c ha)
  have heq : u ∘ diskSource c a = fun _ => 0 :=
    Measure.eq_of_ae_eq (μ := logCircleMeasure) he hm continuous_const
  rw [← diskSource_range c ha]
  rintro _ ⟨t, rfl⟩
  exact congrFun heq t

/-- A fixed L² density times the moving kernel is uniformly integrable for every point in the
whole plane. The radius only has to be positive and no separation from the circle is used. -/
theorem raw_disk_uniformIntegrable (c : ℂ) {a : ℝ} (ha : 0 < a) {ρ : LogTheta → ℂ}
    (hρ : MemLp ρ 2 logCircleMeasure) :
    UniformIntegrable
      (fun x t => ρ t * Hankel.raw ‖x - diskSource c a t‖) 1 logCircleMeasure := by
  let k (x : ℂ) (t : LogTheta) := Hankel.raw ‖x - diskSource c a t‖
  have hk (x : ℂ) : MemLp (k x) 2 logCircleMeasure := raw_disk_memLp x c ha
  obtain ⟨C, hC, _, hb⟩ := Hankel.raw_disk_bound c ha
  have hnorm (x : ℂ) : eLpNorm (k x) 2 logCircleMeasure ≤ ENNReal.ofReal (Real.sqrt C) := by
    rw [(hk x).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    norm_num [Real.sqrt_eq_rpow, one_div]
    exact Real.rpow_le_rpow (integral_nonneg fun _ => sq_nonneg _) (hb x) (by positivity)
  have hmain (x : ℂ) (μ : Measure LogTheta) (hμ : μ ≤ logCircleMeasure) :
      eLpNorm (fun t => ρ t * k x t) 1 μ ≤
      eLpNorm ρ 2 μ * ENNReal.ofReal (Real.sqrt C) := by
    have hu := (hk x).aestronglyMeasurable.mono_measure hμ
    have hv := hρ.aestronglyMeasurable.mono_measure hμ
    exact (eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hu hv).trans
      (mul_le_mul_right ((eLpNorm_mono_measure _ hμ).trans (hnorm x)) _)
  refine ⟨fun x => hρ.aestronglyMeasurable.mul (hk x).aestronglyMeasurable, ?_, ?_⟩
  · intro ε hε
    have hu := unifIntegrable_const (ι := ℂ) (by norm_num) (by norm_num) hρ
    obtain ⟨δ, hd, hh⟩ := hu (ε := ε / Real.sqrt C) (by positivity)
    refine ⟨δ, hd, fun x s hs hms => ?_⟩
    have hr := hh x s hs hms
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hs] at hr ⊢
    apply (hmain x _ Measure.restrict_le_self).trans
    refine (mul_le_mul_left hr _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ (by positivity)]
  · let Z := eLpNorm ρ 2 logCircleMeasure * ENNReal.ofReal (Real.sqrt C)
    have hZ : Z ≠ ∞ := (ENNReal.mul_lt_top hρ.eLpNorm_lt_top ENNReal.ofReal_lt_top).ne
    refine ⟨Z.toNNReal, fun x => ?_⟩
    rw [ENNReal.coe_toNNReal hZ]
    exact hmain x _ le_rfl

theorem const_raw_disk_uniformIntegrable (z c : ℂ) {a : ℝ} (ha : 0 < a) {ρ : LogTheta → ℂ}
    (hρ : MemLp ρ 2 logCircleMeasure) :
    UniformIntegrable
      (fun x t => ρ t * (z * Hankel.raw ‖x - diskSource c a t‖)) 1 logCircleMeasure := by
  simp_rw [mul_left_comm (ρ _) z, ← mul_assoc]
  exact raw_disk_uniformIntegrable c ha (hρ.const_mul z)

theorem hankel0_disk_uniformIntegrable (c : ℂ) {a : ℝ} (ha : 0 < a) {ρ : LogTheta → ℂ}
    (hρ : MemLp ρ 2 logCircleMeasure) :
    UniformIntegrable
      (fun x t => ρ t * hankel0 ‖x - diskSource c a t‖) 1 logCircleMeasure := by
  simp_rw [hankel0, div_eq_inv_mul]
  exact const_raw_disk_uniformIntegrable _ c ha hρ

end FPW
