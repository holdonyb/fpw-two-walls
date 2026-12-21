import FPW.BesselOrders
import FPW.BesselZeros
import FPW.Oscillation
import FPW.PlaneWave
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Circular coefficients of a C² field in a ball

The radius is allowed to pass through zero. This supplies the continuity
needed at zero in the Wronskian argument without any a priori expansion.
-/

noncomputable section

namespace FPW.RegularFourier

open Filter MeasureTheory Topology Set Metric
open scoped Real

def point (r t : ℝ) : ℂ := (r : ℂ) * oscExp t

def weight (n : ℤ) (t : ℝ) : ℂ := oscExp (-(n : ℝ) * t)

def mean (n : ℤ) (f : ℝ → ℂ) : ℂ :=
  (∫ t in (0 : ℝ)..2 * π, weight n t * f t) / ((2 * π : ℝ) : ℂ)

def trace (v : ℂ → ℂ) (r t : ℝ) : ℂ := v (point r t)

def radial (v : ℂ → ℂ) (r t : ℝ) : ℂ := fderiv ℝ v (point r t) (oscExp t)

def radial₂ (v : ℂ → ℂ) (r t : ℝ) : ℂ :=
  fderiv ℝ (fderiv ℝ v) (point r t) (oscExp t) (oscExp t)

def coeff (v : ℂ → ℂ) (n : ℤ) (r : ℝ) : ℂ := mean n (trace v r)
def coeffD (v : ℂ → ℂ) (n : ℤ) (r : ℝ) : ℂ := mean n (radial v r)
def coeffDD (v : ℂ → ℂ) (n : ℤ) (r : ℝ) : ℂ := mean n (radial₂ v r)

theorem norm_point (r t : ℝ) : ‖point r t‖ = |r| := by
  rw [point, norm_mul, norm_oscExp, Complex.norm_real, Real.norm_eq_abs, mul_one]

theorem norm_weight (n : ℤ) (t : ℝ) : ‖weight n t‖ = 1 := norm_oscExp _

theorem point_mem {R r : ℝ} (hr : |r| < R) (t : ℝ) : point r t ∈ ball (0 : ℂ) R := by
  rw [mem_ball, dist_zero_right, norm_point]
  exact hr

theorem continuous_point (r : ℝ) : Continuous (point r) := by unfold point oscExp; fun_prop

theorem continuous_weight (n : ℤ) : Continuous (weight n) := by unfold weight oscExp; fun_prop

theorem hasDerivAt_point_radial (r t : ℝ) :
    HasDerivAt (fun s => point s t) (oscExp t) r := by
  refine (((hasDerivAt_id' r).ofReal_comp).mul_const (oscExp t)).congr_deriv ?_
  rw [Complex.ofReal_one, one_mul]

theorem mean_norm_le (n : ℤ) {f : ℝ → ℂ} {B : ℝ} (hf : ∀ t, ‖f t‖ ≤ B) :
    ‖mean n f‖ ≤ B := by
  have hp : 0 < 2 * π := by positivity
  rw [mean, norm_div, Complex.norm_of_nonneg hp.le, div_le_iff₀ hp]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t => weight n t * f t) (C := B) (a := 0) (b := 2 * π)
    (fun t _ => by rw [norm_mul, norm_weight, one_mul]; exact hf t)
  simpa only [sub_zero, abs_of_pos hp] using hi

variable {R : ℝ} {v : ℂ → ℂ}

theorem contDiffOn_fderiv (hv : Helmholtz 1 v (ball 0 R)) :
    ContDiffOn ℝ 1 (fderiv ℝ v) (ball 0 R) :=
  hv.1.fderiv_of_isOpen isOpen_ball (by norm_num)

theorem continuousOn_hess (hv : Helmholtz 1 v (ball 0 R)) :
    ContinuousOn (fderiv ℝ (fderiv ℝ v)) (ball 0 R) :=
  ((contDiffOn_fderiv hv).fderiv_of_isOpen isOpen_ball (m := 0) (by norm_num)).continuousOn

theorem hasD (hv : Helmholtz 1 v (ball 0 R)) {X : ℂ} (hX : X ∈ ball (0 : ℂ) R) :
    HasFDerivAt v (fderiv ℝ v X) X :=
  ((hv.1.contDiffAt (isOpen_ball.mem_nhds hX)).differentiableAt (by norm_num)).hasFDerivAt

theorem hasDD (hv : Helmholtz 1 v (ball 0 R)) {X : ℂ} (hX : X ∈ ball (0 : ℂ) R) :
    HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) X) X :=
  (((contDiffOn_fderiv hv).contDiffAt (isOpen_ball.mem_nhds hX)).differentiableAt
    one_ne_zero).hasFDerivAt

theorem point_continuousOn {E : Type*} [TopologicalSpace E] {F : ℂ → E}
    (hc : ContinuousOn F (ball (0 : ℂ) R)) {r : ℝ} (hr : |r| < R) :
    Continuous (fun t => F (point r t)) :=
  hc.comp_continuous (continuous_point r) (point_mem hr)

theorem continuous_trace (hv : Helmholtz 1 v (ball 0 R)) {r : ℝ} (hr : |r| < R) :
    Continuous (trace v r) := point_continuousOn hv.1.continuousOn hr

theorem continuous_radial (hv : Helmholtz 1 v (ball 0 R)) {r : ℝ} (hr : |r| < R) :
    Continuous (radial v r) :=
  (point_continuousOn (contDiffOn_fderiv hv).continuousOn hr).clm_apply
    (by unfold oscExp; fun_prop)

theorem continuous_radial₂ (hv : Helmholtz 1 v (ball 0 R)) {r : ℝ} (hr : |r| < R) :
    Continuous (radial₂ v r) := by
  have he : Continuous oscExp := by unfold oscExp; fun_prop
  exact ((point_continuousOn (continuousOn_hess hv) hr).clm_apply he).clm_apply he

theorem hasDerivAt_trace (hv : Helmholtz 1 v (ball 0 R)) {r : ℝ} (hr : |r| < R) (t : ℝ) :
    HasDerivAt (fun s => trace v s t) (radial v r t) r :=
  (hasD hv (point_mem hr t)).comp_hasDerivAt r (hasDerivAt_point_radial r t)

theorem hasDerivAt_radial (hv : Helmholtz 1 v (ball 0 R)) {r : ℝ} (hr : |r| < R) (t : ℝ) :
    HasDerivAt (fun s => radial v s t) (radial₂ v r t) r := by
  have h := (hasDD hv (point_mem hr t)).comp_hasDerivAt r (hasDerivAt_point_radial r t)
  refine (h.clm_apply (hasDerivAt_const r (oscExp t))).congr_deriv ?_
  rw [map_zero, add_zero]
  rfl

private theorem mean_hasDerivAt (n : ℤ) {r : ℝ} (hr : |r| < R)
    {F G : ℝ → ℝ → ℂ} (hF : ∀ s, |s| < R → Continuous (F s))
    (hG : ∀ s, |s| < R → Continuous (G s))
    (hd : ∀ s, |s| < R → ∀ t, HasDerivAt (fun u => F u t) (G s t) s)
    (hb : ∀ ρ < R, ∃ B, ∀ s, |s| < ρ → ∀ t, ‖G s t‖ ≤ B) :
    HasDerivAt (fun s => mean n (F s)) (mean n (G r)) r := by
  obtain ⟨ρ, hρ, hρR⟩ := exists_between hr
  obtain ⟨B, hB⟩ := hb ρ hρR
  have hU : {s : ℝ | |s| < ρ} ∈ 𝓝 r := (isOpen_lt continuous_abs continuous_const).mem_nhds hρ
  have hc {s : ℝ} (hs : |s| < R) : Continuous (fun t => weight n t * F s t) :=
    (continuous_weight n).mul (hF s hs)
  have hd' : Continuous (fun t => weight n t * G r t) := (continuous_weight n).mul (hG r hr)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s t => weight n t * F s t) (F' := fun s t => weight n t * G s t)
    (bound := fun _ => B) (a := 0) (b := 2 * π) (μ := volume) hU ?_
    ((hc hr).intervalIntegrable _ _) hd'.aestronglyMeasurable ?_
    (continuous_const.intervalIntegrable _ _) ?_).2.div_const ((2 * π : ℝ) : ℂ)
  · filter_upwards [hU] with s hs
    exact (hc (lt_trans hs hρR)).aestronglyMeasurable
  · exact .of_forall fun t _ s hs => by
      rw [norm_mul, norm_weight, one_mul]
      exact hB s hs t
  · exact .of_forall fun t _ s hs => (hd s (lt_trans hs hρR) t).const_mul (weight n t)

theorem coeff_hasDerivAt (hv : Helmholtz 1 v (ball 0 R)) (n : ℤ) {r : ℝ} (hr : |r| < R) :
    HasDerivAt (coeff v n) (coeffD v n r) r := by
  refine mean_hasDerivAt n hr (F := trace v) (G := radial v)
    (fun _ => continuous_trace hv) (fun _ => continuous_radial hv)
    (fun _ => hasDerivAt_trace hv) ?_
  intro ρ hρ
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn
    ((contDiffOn_fderiv hv).continuousOn.mono (closedBall_subset_ball hρ))
  refine ⟨B, fun s hs t => ?_⟩
  have he := (fderiv ℝ v (point s t)).le_opNorm (oscExp t)
  rw [norm_oscExp, mul_one] at he
  exact he.trans (hB _ (ball_subset_closedBall (point_mem hs t)))

theorem coeffD_hasDerivAt (hv : Helmholtz 1 v (ball 0 R)) (n : ℤ) {r : ℝ} (hr : |r| < R) :
    HasDerivAt (coeffD v n) (coeffDD v n r) r := by
  refine mean_hasDerivAt n hr (F := radial v) (G := radial₂ v)
    (fun _ => continuous_radial hv) (fun _ => continuous_radial₂ hv)
    (fun _ => hasDerivAt_radial hv) ?_
  intro ρ hρ
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn
    (f := fderiv ℝ (fderiv ℝ v)) ((continuousOn_hess hv).mono (closedBall_subset_ball hρ))
  refine ⟨B, fun s hs t => ?_⟩
  let L := fderiv ℝ (fderiv ℝ v) (point s t)
  have h₁ := (L (oscExp t)).le_opNorm (oscExp t)
  have h₂ := L.le_opNorm (oscExp t)
  rw [norm_oscExp, mul_one] at h₁ h₂
  exact h₁.trans (h₂.trans (hB _ (ball_subset_closedBall (point_mem hs t))))

end FPW.RegularFourier
