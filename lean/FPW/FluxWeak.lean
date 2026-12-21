import FPW.Radiation
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Compactly tested Helmholtz identity on an arbitrary open subset of the plane

All pairings below are complex bilinear. If the caller wants a conjugate
it must be included in the test function. Only the test is global C¹.
The values of the solution away from the open set require no regularity.
-/
noncomputable section
namespace FPW.Flow
open Set Filter MeasureTheory
open scoped Topology

variable {Ω : Set ℂ} {k : ℝ} {u φ : ℂ → ℂ}

/-- A continuous factor supported in the open set localizes the other
factor. In particular no measurability off the open set is needed. -/
theorem continuous_localized_mul (hΩ : IsOpen Ω) (hφ : Continuous φ)
    (hs : tsupport φ ⊆ Ω) (hu : ContinuousOn u Ω) :
    Continuous (fun x => φ x * u x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ tsupport φ
  · exact hφ.continuousAt.mul (hu.continuousAt (hΩ.mem_nhds (hs hx)))
  · refine (continuousAt_const (y := (0:ℂ))).congr ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    rw [hy, Pi.zero_apply, zero_mul]

theorem integrable_localized_mul (hΩ : IsOpen Ω) (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) (hu : ContinuousOn u Ω) :
    Integrable (fun x => φ x * u x) :=
  (continuous_localized_mul hΩ hφ hs hu).integrable_of_hasCompactSupport
    (hc.mul_right (f' := u))

theorem directional_C1 (hΩ : IsOpen Ω) (hu : Helmholtz k u Ω) (e : ℂ) :
    ContDiffOn ℝ 1 (fun x => fderiv ℝ u x e) Ω :=
  (hu.1.fderiv_of_isOpen hΩ (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply
    contDiffOn_const

theorem second_continuousOn (hΩ : IsOpen Ω) (hu : Helmholtz k u Ω) (e : ℂ) :
    ContinuousOn (second u e) Ω := by
  have h : ContDiffOn ℝ 0 (fderiv ℝ (fun y => fderiv ℝ u y e)) Ω :=
    (directional_C1 hΩ hu e).fderiv_of_isOpen hΩ (by norm_num)
  exact (h.clm_apply contDiffOn_const).continuousOn

variable (hΩ : IsOpen Ω) (hu : Helmholtz k u Ω) (hφ : ContDiff ℝ 1 φ)
  (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω)

include hΩ hu hφ hc hs

theorem weak_mul_integrable : Integrable (fun x => φ x * u x) :=
  integrable_localized_mul hΩ hφ.continuous hc hs hu.1.continuousOn

theorem weak_rhs_integrable : Integrable (fun x => (k:ℂ)^2 * φ x * u x) := by
  simpa only [mul_assoc] using (weak_mul_integrable hΩ hu hφ hc hs).const_mul ((k:ℂ)^2)

theorem weak_dir_integrable (e : ℂ) :
    Integrable (fun x => fderiv ℝ φ x e * fderiv ℝ u x e) :=
  integrable_localized_mul hΩ
    ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    (hc.fderiv_apply ℝ e) ((tsupport_fderiv_apply_subset ℝ e).trans hs)
    (directional_C1 hΩ hu e).continuousOn

theorem weak_lhs_integrable :
    Integrable (fun x => fderiv ℝ φ x 1 * fderiv ℝ u x 1 +
      fderiv ℝ φ x Complex.I * fderiv ℝ u x Complex.I) :=
  (weak_dir_integrable hΩ hu hφ hc hs 1).add (weak_dir_integrable hΩ hu hφ hc hs Complex.I)

theorem weak_second_integrable (e : ℂ) : Integrable (fun x => φ x * second u e x) :=
  integrable_localized_mul hΩ hφ.continuous hc hs (second_continuousOn hΩ hu e)

theorem weak_first_integrable (e : ℂ) : Integrable (fun x => φ x * fderiv ℝ u x e) :=
  integrable_localized_mul hΩ hφ.continuous hc hs (directional_C1 hΩ hu e).continuousOn

/-- Directional formula on the whole plane with both supports accounted for. -/
theorem weak_direction (e : ℂ) :
    (∫ x : ℂ, fderiv ℝ φ x e * fderiv ℝ u x e) = -∫ x : ℂ, φ x * second u e x := by
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := φ) (g := fun x => fderiv ℝ u x e) (v := e)
    (weak_dir_integrable hΩ hu hφ hc hs e) (weak_second_integrable hΩ hu hφ hc hs e)
    (weak_first_integrable hΩ hu hφ hc hs e)
    (fun x _ => hφ.differentiable one_ne_zero x)
    (fun _ hx => ((directional_C1 hΩ hu e).contDiffAt
      (hΩ.mem_nhds (hs hx))).differentiableAt one_ne_zero)
  exact neg_eq_iff_eq_neg.mp h.symm

/-- The weak Helmholtz identity, with ambient volume and no conjugation. -/
theorem weak :
    (∫ x : ℂ, fderiv ℝ φ x 1 * fderiv ℝ u x 1 +
      fderiv ℝ φ x Complex.I * fderiv ℝ u x Complex.I) =
    ∫ x : ℂ, (k:ℂ)^2 * φ x * u x := by
  rw [integral_add (weak_dir_integrable hΩ hu hφ hc hs 1)
    (weak_dir_integrable hΩ hu hφ hc hs Complex.I),
    weak_direction hΩ hu hφ hc hs 1, weak_direction hΩ hu hφ hc hs Complex.I,
    ← neg_add, ← integral_add (weak_second_integrable hΩ hu hφ hc hs 1)
      (weak_second_integrable hΩ hu hφ hc hs Complex.I), ← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ tsupport φ
  · rw [← mul_add, eq_neg_of_add_eq_zero_left (hu.2 x (hs hx))]
    ring
  · rw [image_eq_zero_of_notMem_tsupport hx]
    ring

end FPW.Flow
