import FPW.IncidentAngular
import FPW.WallOrbit
import FPW.RegularHelmholtz

/-!
# Physical interpretation of regular incident traces on moving curves

The norm margin at the last circle gives one neighborhood for the whole
closed cylinder. At a single height only its own margin is needed.
-/

noncomputable section

namespace FPW.IncidentAngular

open IncidentWallBasis RegularInput ModeBanach Set Filter Metric Topology

variable {L x a R : ℝ} {q : ℕ}

theorem field_mem (hx : x ∈ Icc 0 (2*L)) (hq : 4 ≤ q)
    {g : Space} (hg : ‖X a hx hq g‖ < R) (t : ℝ) :
    WallSolution.point L a q g x t ∈ ball (0 : ℂ) R := by
  rw [WallSolution.point, ← X_apply a hx hq g t]
  exact mem_ball_zero_iff.mpr (((X a hx hq g).norm_coe_le_norm t).trans_lt hg)

theorem field_eventually_in_ball (L : ℝ) (hq : 4 ≤ q) (hr : |a| * Real.exp (2*L) < R) :
    ∀ᶠ g in 𝓝 (0 : Space), ∀ y ∈ Icc 0 (2*L), ∀ t,
      WallSolution.point L a q g y t ∈ ball (0 : ℂ) R := by
  filter_upwards [X_eventually_all_lt L hq hr] with g hg y hy t
  exact field_mem hy hq (hg y hy) t

theorem field_differentiable (hx : x ∈ Icc 0 (2*L)) (hq : 4 ≤ q)
    (hr : |a| * Real.exp x < R) :
    ∀ᶠ g in 𝓝 (0 : Space), ∀ v θ, DifferentiableAt ℝ (evaluate R v)
      (WallSolution.point L a q g x θ) := by
  filter_upwards [X_eventually_lt hx hq hr] with g hg v θ
  exact ((evaluate_helmholtz R v).1.contDiffAt
    (isOpen_ball.mem_nhds (field_mem hx hq hg θ))).differentiableAt (by norm_num)

theorem field_continuous (hx : x ∈ Icc 0 (2*L)) (hq : 4 ≤ q)
    (hr : |a| * Real.exp x < R) :
    ∀ᶠ g in 𝓝 (0 : Space), ∀ v,
      Continuous (fun θ => evaluate R v (WallSolution.point L a q g x θ)) := by
  filter_upwards [X_eventually_lt hx hq hr] with g hg v
  have hx' : Continuous (WallSolution.point L a q g x) :=
    (X a hx hq g).continuous.congr (X_apply a hx hq g)
  exact (evaluate_helmholtz R v).1.continuousOn.comp_continuous hx' (field_mem hx hq hg)

theorem field_radial_continuous (hx : x ∈ Icc 0 (2*L)) (hq : 4 ≤ q)
    (hr : |a| * Real.exp x < R) :
    ∀ᶠ g in 𝓝 (0 : Space), ∀ v,
      Continuous (fun θ => fderiv ℝ (evaluate R v) (WallSolution.point L a q g x θ)
        (WarpCylinder.P₁ a (WarpCylinder.coeff L q g) (WarpCylinder.coord x θ))) := by
  filter_upwards [X_eventually_lt hx hq hr] with g hg v
  have hx' : Continuous (WallSolution.point L a q g x) :=
    (X a hx hq g).continuous.congr (X_apply a hx hq g)
  have hd := (RegularFourier.contDiffOn_fderiv (evaluate_helmholtz R v)).continuousOn
  exact (hd.comp_continuous hx' (field_mem hx hq hg)).clm_apply
    ((radial a hx hq g).continuous.congr (radial_val a hx hq g))

theorem field_tangent (hx : x ∈ Icc 0 (2*L)) (hq : 4 ≤ q)
    (hr : |a| * Real.exp x < R) :
    ∀ᶠ g in 𝓝 (0 : Space), ∀ v t,
      HasDerivAt (fun θ => evaluate R v (WallSolution.point L a q g x θ))
        (fderiv ℝ (evaluate R v) (WallSolution.point L a q g x t) (X' a hx hq g t)) t := by
  filter_upwards [field_differentiable hx hq hr] with g hg v t
  exact (hg v t).hasFDerivAt.comp_hasDerivAt t
    ((X_hasDerivAt a hx hq g t).congr_of_eventuallyEq
      (Eventually.of_forall fun θ => (X_apply a hx hq g θ).symm))

end FPW.IncidentAngular
