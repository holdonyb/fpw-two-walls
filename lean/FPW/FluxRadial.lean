import FPW.FluxCut
import FPW.FluxTest
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.Basic

noncomputable section

namespace FPW.Flow

open MeasureTheory Set Metric
open scoped Topology

/-! Radial multiplier and the fixed weight after rescaling. -/

def radial (R : ℝ) (x : ℂ) : ℝ := 1 - chi (‖x‖^2 / R^2)

def weight (x : ℂ) : ℝ := 2 * chiD (‖x‖^2)

theorem weight_nonneg (x : ℂ) : 0 ≤ weight x := mul_nonneg zero_le_two (chiD_nonneg _)

theorem weight_le_three (x : ℂ) : weight x ≤ 3 := by
  rw [weight]
  linarith [chiD_le (‖x‖^2)]

theorem weight_le (x : ℂ) : weight x ≤ 8 :=
  (weight_le_three x).trans (by norm_num)

theorem weight_continuous : Continuous weight :=
  continuous_const.mul (chiD_continuous.comp (continuous_norm.pow 2))

theorem weight_pos_open {x : ℂ} (h₁ : 1 < ‖x‖^2) (h₂ : ‖x‖^2 < 2) :
    0 < weight x := mul_pos zero_lt_two (chiD_pos h₁ h₂)

theorem weight_pos {x : ℂ} (hx : ‖x‖^2 = 3/2) : 0 < weight x :=
  weight_pos_open (by linarith) (by linarith)

theorem weight_sqrt_pos : 0 < weight (Real.sqrt (3/2) : ℂ) := by
  apply weight_pos
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by norm_num)]

theorem weight_zero_left {x : ℂ} (hx : ‖x‖^2 ≤ 1) : weight x = 0 := by
  rw [weight, chiD_zero_left hx, mul_zero]

theorem weight_zero_right {x : ℂ} (hx : 2 ≤ ‖x‖^2) : weight x = 0 := by
  rw [weight, chiD_zero_right hx, mul_zero]

theorem weight_support :
    Function.support weight = {x : ℂ | 1 < ‖x‖^2 ∧ ‖x‖^2 < 2} := by
  ext x
  rw [Function.mem_support, mem_setOf_eq]
  exact ⟨fun hx => ⟨lt_of_not_ge (fun h => hx (weight_zero_left h)),
    lt_of_not_ge (fun h => hx (weight_zero_right h))⟩,
    fun h => (weight_pos_open h.1 h.2).ne'⟩

theorem weight_tsupport_sq :
    tsupport weight ⊆ {x : ℂ | 1 ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ 2} := by
  unfold tsupport
  rw [weight_support]
  refine closure_minimal (fun _ hx => ⟨hx.1.le, hx.2.le⟩) ?_
  exact (isClosed_le continuous_const (continuous_norm.pow 2)).inter
    (isClosed_le (continuous_norm.pow 2) continuous_const)

theorem weight_tsupport :
    tsupport weight ⊆ {x : ℂ | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2} := by
  intro x hx
  obtain ⟨hl, hr⟩ := weight_tsupport_sq hx
  exact ⟨by nlinarith [norm_nonneg x], by nlinarith⟩

theorem weight_compact : HasCompactSupport weight := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 2)
  intro x hx
  rw [mem_closedBall, dist_zero_right, not_le] at hx
  exact weight_zero_right (by nlinarith)

theorem weight_integrable : Integrable weight volume :=
  weight_continuous.integrable_of_hasCompactSupport weight_compact

theorem radial_nonneg (R : ℝ) (x : ℂ) : 0 ≤ radial R x :=
  sub_nonneg.mpr (chi_le_one _)

theorem radial_le_one (R : ℝ) (x : ℂ) : radial R x ≤ 1 :=
  sub_le_self _ (chi_nonneg _)

theorem radial_C1 (R : ℝ) : ContDiff ℝ 1 (radial R) :=
  contDiff_const.sub (chi_C1.comp ((contDiff_id.norm_sq ℝ).div_const _))

variable {R : ℝ}

private theorem ratio_small (hR : 0 < R) {x : ℂ} (hx : ‖x‖ ≤ R) :
    ‖x‖^2 / R^2 ≤ 1 := by
  rw [div_le_iff₀ (by positivity), one_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) hx _

private theorem ratio_large (hR : 0 < R) {x : ℂ} (hx : 2 * R ≤ ‖x‖) :
    2 ≤ ‖x‖^2 / R^2 := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [pow_le_pow_left₀ (by positivity) hx 2]

theorem radial_one (hR : 0 < R) {x : ℂ} (hx : ‖x‖ ≤ R) : radial R x = 1 := by
  rw [radial, chi_zero (ratio_small hR hx), sub_zero]

theorem radial_zero (hR : 0 < R) {x : ℂ} (hx : 2 * R ≤ ‖x‖) : radial R x = 0 := by
  rw [radial, chi_one (ratio_large hR hx), sub_self]

theorem radial_compact (hR : 0 < R) : HasCompactSupport (radial R) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (2*R))
  intro x hx
  rw [mem_closedBall, dist_zero_right, not_le] at hx
  exact radial_zero hR hx.le

/-- The formula is in real coordinates, so there is no conjugation of
one coordinate when the derivative is evaluated along the radial vector. -/
theorem radial_grad_apply (R : ℝ) (x y : ℂ) :
    fderiv ℝ (radial R) x y =
      -(2 * chiD (‖x‖ ^ 2 / R ^ 2) / R ^ 2) * (x.re * y.re + x.im * y.im) := by
  have hr := Complex.reCLM.hasFDerivAt (x := x)
  have hi := Complex.imCLM.hasFDerivAt (x := x)
  have hsq := (hr.mul hr).add (hi.mul hi)
  have hn : HasFDerivAt (fun z : ℂ => ‖z‖^2 / R^2)
      ((R^2)⁻¹ • ((x.re • Complex.reCLM + x.re • Complex.reCLM) +
        (x.im • Complex.imCLM + x.im • Complex.imCLM))) x := by
    refine (hsq.mul_const (R^2)⁻¹).congr_of_eventuallyEq (Filter.Eventually.of_forall ?_)
    intro z
    change ‖z‖^2 / R^2 = _
    rw [div_eq_mul_inv, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rfl
  have h := ((chi_hasDerivAt _).comp_hasFDerivAt x hn).const_sub (1 : ℝ)
  have he : HasFDerivAt (radial R) _ x := h
  rw [he.fderiv]
  simp only [neg_apply, smul_apply, add_apply, smul_eq_mul, Complex.reCLM_apply,
    Complex.imCLM_apply]
  ring

private theorem radial_grad_zero {x : ℂ} (hz : chiD (‖x‖ ^ 2 / R ^ 2) = 0) :
    fderiv ℝ (radial R) x = 0 := by
  ext y
  simp [radial_grad_apply, hz]

theorem radial_grad_tsupport (hR : 0 < R) :
    tsupport (fderiv ℝ (radial R)) ⊆ {x : ℂ | R ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * R} := by
  refine closure_minimal ?_ ((isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const))
  intro x hx
  rw [Function.mem_support] at hx
  exact ⟨le_of_not_gt (fun h => hx (radial_grad_zero (chiD_zero_left (ratio_small hR h.le)))),
    le_of_not_gt (fun h => hx (radial_grad_zero (chiD_zero_right (ratio_large hR h.le))))⟩

private theorem grad_coords (hR : 0 < R) (x : ℂ) :
    R^2 * fderiv ℝ (radial R) (R • x) 1 = -weight x * (R • x).re ∧
    R^2 * fderiv ℝ (radial R) (R • x) Complex.I = -weight x * (R • x).im := by
  have h : ‖R • x‖^2 / R^2 = ‖x‖^2 := by
    rw [norm_smul, Real.norm_of_nonneg hR.le, mul_pow]
    field_simp
  rw [radial_grad_apply, radial_grad_apply, h, weight, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im]
  constructor <;> field_simp <;> ring

private theorem radial_coordinates (z : ℂ) (L : ℂ →L[ℝ] ℂ) :
    (z.re : ℂ) * L 1 + (z.im : ℂ) * L Complex.I = L z := by
  rw [← Complex.real_smul, ← Complex.real_smul, ← map_smul, ← map_smul, ← map_add,
    Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]

/-- The complex identity fixes the sign before the imaginary part is taken. -/
theorem pair_scaled (u : Field) (hR : 0 < R) (x : ℂ) :
    (R^2 : ℝ) • pair u (radial R) (R • x) =
      (-weight x) • (star (u (R • x)) * fderiv ℝ u (R • x) (R • x)) := by
  obtain ⟨hr, hi⟩ := grad_coords hR x
  rw [pair, Complex.real_smul (x := R^2), Complex.real_smul (x := -weight x),
    mul_left_comm _ (star _),
    mul_add, ← mul_assoc, ← mul_assoc _ _ (fderiv ℝ u (R • x) Complex.I),
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, hr, hi,
    Complex.ofReal_mul, Complex.ofReal_mul]
  rw [← radial_coordinates (R • x) (fderiv ℝ u (R • x))]
  ring

theorem pair_scaled_im (u : Field) (hR : 0 < R) (x : ℂ) :
    R^2 * (pair u (radial R) (R • x)).im =
      -weight x * (star (u (R • x)) * fderiv ℝ u (R • x) (R • x)).im := by
  have h := congrArg Complex.im (pair_scaled u hR x)
  simpa only [Complex.smul_im, smul_eq_mul] using h

/-- The planar Jacobian cancels the R² in the pointwise identity. -/
theorem weighted_identity (u : Field) (hR : 0 < R) :
    (∫ x : ℂ, weight x * (star (u (R • x)) * fderiv ℝ u (R • x) (R • x)).im) =
      -(∫ x : ℂ, (pair u (radial R) x).im) := by
  have he (x : ℂ) : weight x * (star (u (R • x)) * fderiv ℝ u (R • x) (R • x)).im =
      -(R^2 * (pair u (radial R) (R • x)).im) := by
    rw [pair_scaled_im u hR, neg_mul, neg_neg]
  simp_rw [he]
  rw [integral_neg, integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume (fun x : ℂ => (pair u (radial R) x).im)
      R (hR := hR.le), Complex.finrank_real_complex, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ hR.ne'), one_mul]

theorem weighted_zero (u : Field) (hR : 0 < R)
    (h : (∫ x : ℂ, (pair u (radial R) x).im) = 0) :
    (∫ x : ℂ, weight x * (star (u (R • x)) * fderiv ℝ u (R • x) (R • x)).im) = 0 := by
  rw [weighted_identity u hR, h, neg_zero]

/-- Each unit direction has a positive weight at the same radius. -/
theorem weight_pos_ray {d : ℂ} (hd : ‖d‖ = 1) :
    0 < weight (Real.sqrt (3/2) • d) := by
  apply weight_pos
  rw [norm_smul, hd, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by norm_num)]

theorem weight_mem_annulus {x : ℂ} (hx : weight x ≠ 0) :
    1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 :=
  weight_tsupport (subset_closure (show x ∈ Function.support weight from hx))

theorem weighted_flux_integrable (u : Field) (hR : 0 < R)
    (hi : Integrable (pair u (radial R))) :
    Integrable (fun x : ℂ =>
      weight x * (star (u (R • x)) * fderiv ℝ u (R • x) (R • x)).im) := by
  have him : Integrable (fun x : ℂ => (pair u (radial R) x).im) := hi.im
  refine ((him.comp_smul hR.ne').const_mul (R^2)).neg.congr
    (Filter.Eventually.of_forall ?_)
  intro x
  change -(R^2 * (pair u (radial R) (R • x)).im) = _
  rw [pair_scaled_im u hR, neg_mul, neg_neg]


open Filter

/-- A bounded exceptional set is avoided by the gradient of every sufficiently
large test. The multiplier itself may still equal one throughout that set. -/
theorem eventually_radial_grad_subset {Ω : Set ℂ} (hΩ : Bornology.IsBounded Ωᶜ) :
    ∀ᶠ R : ℝ in atTop, tsupport (fderiv ℝ (radial R)) ⊆ Ω := by
  obtain ⟨B, hB⟩ := hΩ.subset_closedBall (0 : ℂ)
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop B] with R hR hBR x hx
  by_contra hn
  have hp := hB (show x ∈ Ωᶜ from hn)
  rw [mem_closedBall, dist_zero_right] at hp
  exact hBR.not_ge ((radial_grad_tsupport hR hx).1.trans hp)

theorem eventually_radial_grad_exterior {D : Set ℂ} (hD : Bornology.IsBounded D) :
    ∀ᶠ R : ℝ in atTop, tsupport (fderiv ℝ (radial R)) ⊆ exterior D := by
  apply eventually_radial_grad_subset
  rw [exterior, compl_compl]
  exact hD.closure


end FPW.Flow

