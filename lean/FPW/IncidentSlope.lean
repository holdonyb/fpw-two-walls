import FPW.IncidentAngularRegular
import FPW.IncidentEndpointDecay
import FPW.IncidentCurve

/-!
# Low angular coefficients of the regular incident radial derivative

The computation uses the ambient derivative applied to the vector P₁
on the curve. No extension of the coordinate map past the terminal edge
is used. The same neighborhood works for all integers and inputs.
-/

noncomputable section

namespace FPW.IncidentSlope

open Filter Set Topology RegularInput IncidentWallBasis ModeBanach IncidentAngular

variable {L R a x : ℝ} {q : ℕ}

def slope (R a : ℝ) (hx : x ∈ Icc 0 (2*L)) (hq : 4 ≤ q) (n : ℤ) (g : Space) :
    V →L[ℂ] ℂ :=
  (mean n).comp (IncidentRead.gradient R (X a hx hq g) (radial a hx hq g))

theorem slope_analytic (hx : x ∈ Icc 0 (2*L)) (hq : 4 ≤ q)
    (hr : |a| * Real.exp x < R) (n : ℤ) : AnalyticAt ℝ (slope R a hx hq n) 0 := by
  have h := (IncidentRead.gradient_analytic (X_zero_lt hx hq hr) (radial a hx hq 0)).comp₂
    (X_analyticAt a hx hq 0) (radial_analytic a hx hq 0)
  exact (((ContinuousLinearMap.compL ℂ V B ℂ (mean n)).restrictScalars ℝ).analyticAt _).comp h

theorem slope_val (hx : x ∈ Icc 0 (2*L)) (hq : 4 ≤ q) (hr : |a| * Real.exp x < R) :
    ∀ᶠ g in 𝓝 (0 : Space), ∀ v n, slope R a hx hq n g v =
      RegularFourier.mean n (fun t =>
        fderiv ℝ (evaluate R v) (WallSolution.point L a q g x t)
          (WarpCylinder.P₁ a (WarpCylinder.coeff L q g) (WarpCylinder.coord x t))) := by
  filter_upwards [X_eventually_lt hx hq hr] with g hg v n
  rw [slope, ContinuousLinearMap.comp_apply, mean_apply]
  apply congrArg (RegularFourier.mean n)
  funext t
  rw [IncidentRead.gradient_val hg, radial_val, X_apply, WallSolution.point]

theorem slope_family_analytic (hx : x ∈ Icc 0 (2*L)) (hq : 4 ≤ q)
    (hr : |a| * Real.exp x < R) (n : ℤ) (v : V) :
    AnalyticAt ℝ (fun p : Space × V => slope R a hx hq n p.1 p.2) (0,v) :=
  IncidentEndpoint.analytic_apply ((slope_analytic hx hq hr n).comp (x := ((0:Space),v))
    (f := fun p : Space × V => p.1)
    ((ContinuousLinearMap.fst ℝ Space V).analyticAt (0,v)))
      ((ContinuousLinearMap.snd ℝ Space V).analyticAt (0,v))

end FPW.IncidentSlope
