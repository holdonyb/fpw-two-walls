import FPW.BesselWave
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Regularity of the angular superposition on the entire plane

There is no use of a polar change of coordinates for derivatives at the origin.
Every directional derivative is another integral with a continuous angular weight.
-/

noncomputable section

namespace FPW

open Filter MeasureTheory Topology
open scoped Real ContDiff

def waveAngularIntegral (w : ℝ → ℂ) (X : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..2 * π, w t * planeWave 1 (-oscExp t) X

private theorem angularPhase_continuous :
    Continuous (fun t => planePhase 1 (-oscExp t)) := by
  unfold planePhase oscExp
  fun_prop

private theorem angularPhase_apply_continuous (e : ℂ) :
    Continuous (fun t => planePhase 1 (-oscExp t) e) :=
  angularPhase_continuous.clm_apply continuous_const

private theorem angularWave_continuous (X : ℂ) :
    Continuous (fun t => planeWave 1 (-oscExp t) X) := by
  unfold planeWave oscExp
  fun_prop

private def angularD (w : ℝ → ℂ) (X : ℂ) (t : ℝ) : ℂ →L[ℝ] ℂ :=
  w t • (planeWave 1 (-oscExp t) X • planePhase 1 (-oscExp t))

private theorem angularD_continuous {w : ℝ → ℂ} (hw : Continuous w) (X : ℂ) :
    Continuous (angularD w X) :=
  hw.smul ((angularWave_continuous X).smul angularPhase_continuous)

private theorem angular_hasFDerivAt {w : ℝ → ℂ} (hw : Continuous w) (X : ℂ) :
    HasFDerivAt (waveAngularIntegral w) (∫ t in (0 : ℝ)..2 * π, angularD w X t) X := by
  have hc : Continuous (fun t => ‖w t‖ * ‖planePhase 1 (-oscExp t)‖) :=
    hw.norm.mul angularPhase_continuous.norm
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun Y t => w t * planeWave 1 (-oscExp t) Y) (F' := angularD w)
    (bound := fun t => ‖w t‖ * ‖planePhase 1 (-oscExp t)‖)
    (s := Set.univ) (Filter.univ_mem : Set.univ ∈ 𝓝 X)
    (.of_forall fun Y => (hw.mul (angularWave_continuous Y)).aestronglyMeasurable)
    ((hw.mul (angularWave_continuous X)).intervalIntegrable _ _)
    (angularD_continuous hw X).aestronglyMeasurable ?_ (hc.intervalIntegrable _ _) ?_
  · exact .of_forall fun t _ Y _ => by
      simp only [angularD, norm_smul, norm_planeWave, one_mul, le_refl]
  · exact .of_forall fun t _ Y _ => (hasFDerivAt_planeWave 1 (-oscExp t) Y).const_mul (w t)

theorem waveAngularIntegral_fderiv_apply {w : ℝ → ℂ} (hw : Continuous w) (X e : ℂ) :
    fderiv ℝ (waveAngularIntegral w) X e =
      waveAngularIntegral (fun t => w t * planePhase 1 (-oscExp t) e) X := by
  rw [(angular_hasFDerivAt hw X).fderiv,
    ContinuousLinearMap.intervalIntegral_apply ((angularD_continuous hw X).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [angularD, smul_apply, smul_eq_mul]
  ring

theorem waveAngularIntegral_contDiff {w : ℝ → ℂ} (hw : Continuous w) (n : ℕ) :
    ContDiff ℝ n (waveAngularIntegral w) := by
  induction n generalizing w with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun X => (angular_hasFDerivAt hw X).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨fun X => (angular_hasFDerivAt hw X).differentiableAt, by simp, ?_⟩
    intro e
    simp_rw [waveAngularIntegral_fderiv_apply hw]
    exact ih (hw.mul (angularPhase_apply_continuous e))

theorem waveAngularIntegral_second {w : ℝ → ℂ} (hw : Continuous w) (e X : ℂ) :
    second (waveAngularIntegral w) e X =
      waveAngularIntegral (fun t =>
        w t * planePhase 1 (-oscExp t) e * planePhase 1 (-oscExp t) e) X := by
  unfold second
  simp_rw [waveAngularIntegral_fderiv_apply hw]
  exact waveAngularIntegral_fderiv_apply (hw.mul (angularPhase_apply_continuous e)) X e

private theorem waveAngularIntegral_add {w v : ℝ → ℂ} (hw : Continuous w) (hv : Continuous v)
    (X : ℂ) : waveAngularIntegral w X + waveAngularIntegral v X =
      waveAngularIntegral (fun t => w t + v t) X := by
  unfold waveAngularIntegral
  simp_rw [add_mul]
  exact (intervalIntegral.integral_add ((hw.mul (angularWave_continuous X)).intervalIntegrable _ _)
    ((hv.mul (angularWave_continuous X)).intervalIntegrable _ _)).symm

theorem waveAngularIntegral_helmholtz {w : ℝ → ℂ} (hw : Continuous w) (D : Set ℂ) :
    Helmholtz 1 (waveAngularIntegral w) D := by
  refine ⟨?_, ?_⟩
  · simpa using (waveAngularIntegral_contDiff hw 2).contDiffOn (s := D)
  intro X _
  have hs (e : ℂ) : Continuous (fun t =>
      w t * planePhase 1 (-oscExp t) e * planePhase 1 (-oscExp t) e) :=
    (hw.mul (angularPhase_apply_continuous e)).mul (angularPhase_apply_continuous e)
  have hc : Continuous (fun t =>
      w t * planePhase 1 (-oscExp t) 1 * planePhase 1 (-oscExp t) 1 +
      w t * planePhase 1 (-oscExp t) Complex.I * planePhase 1 (-oscExp t) Complex.I) :=
    (hs 1).add (hs Complex.I)
  rw [waveAngularIntegral_second hw, waveAngularIntegral_second hw, Complex.ofReal_one,
    one_pow, one_mul, waveAngularIntegral_add (hs 1) (hs Complex.I),
    waveAngularIntegral_add hc hw]
  unfold waveAngularIntegral
  have h (t : ℝ) :
      (w t * planePhase 1 (-oscExp t) 1 * planePhase 1 (-oscExp t) 1 +
        w t * planePhase 1 (-oscExp t) Complex.I * planePhase 1 (-oscExp t) Complex.I + w t) *
        planeWave 1 (-oscExp t) X = 0 := by
    have hp := planePhase_sq_add 1 (d := -oscExp t) (by simp)
    rw [Complex.ofReal_one, one_pow] at hp
    refine mul_eq_zero.mpr (.inl ?_)
    linear_combination w t * hp
  simp_rw [h]
  simp

theorem besselV0_as_integral :
    besselV0 = (Complex.I / ((2 * π : ℝ) : ℂ)) • waveAngularIntegral oscExp := by
  funext X
  rw [Pi.smul_apply, smul_eq_mul, waveAngularIntegral, div_mul_eq_mul_div, mul_div_assoc,
    besselV0_jacobi, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

theorem besselV0_contDiff : ContDiff ℝ ∞ besselV0 := by
  rw [besselV0_as_integral]
  exact contDiff_const.smul (contDiff_infty.mpr
    (waveAngularIntegral_contDiff (w := oscExp) (by unfold oscExp; fun_prop)))

theorem besselV0_helmholtz (D : Set ℂ) : Helmholtz 1 besselV0 D := by
  rw [besselV0_as_integral]
  exact (waveAngularIntegral_helmholtz (w := oscExp) (by unfold oscExp; fun_prop) D).smul _

theorem radial_besselJ0_helmholtz (D : Set ℂ) :
    Helmholtz 1 (fun X => (besselJ0 ‖X‖ : ℂ)) D := by
  have h : (fun X => (besselJ0 ‖X‖ : ℂ)) =
      ((2 * π : ℝ) : ℂ)⁻¹ • waveAngularIntegral (fun _ => 1) := by
    funext X
    rw [Pi.smul_apply, smul_eq_mul, waveAngularIntegral, ← besselJ0_jacobi, inv_mul_eq_div]
    simp only [one_mul]
  rw [h]
  exact (waveAngularIntegral_helmholtz continuous_const D).smul _

end FPW
