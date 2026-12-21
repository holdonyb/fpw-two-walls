import FPW.WallEndpointMerge
import FPW.CenterParameters
import FPW.WallProblemBase
import FPW.IncidentEndpoint
import FPW.RemoteWall
import FPW.IncidentSlope

/-!
# The actual endpoint data for the chosen radii and layer representation

The same finite outer radius is used for the regular incident field and for
the layer construction. The field may be defined arbitrarily outside the
neighborhood where the density formula holds.
-/

noncomputable section

namespace FPW

open Set Filter Topology ModeBanach RegularInput WallEndpointMerge

theorem WallEndpointMerge.Readings.congr {L a : ℝ} {q : ℕ} {v₀ : V}
    {F G : Parameters → Field} (h : Readings L a q v₀ F)
    (he : F =ᶠ[𝓝 ((0 : Space),v₀)] G) : Readings L a q v₀ G := by
  obtain ⟨z,hz,hv,hd⟩ := h
  refine ⟨z,hz,?_,?_⟩
  · filter_upwards [hv, he] with p hp hp'
    rwa [← hp']
  · intro n
    apply (hd n).congr
    filter_upwards [he] with p hp
    rw [hp]

namespace CenterParameters

abbrev DensityFamily := Space → V →L[ℂ] LogCircleL2

abbrev DensityFunction := Space → V → LogCircleL2

def observedTotal (ρ : DensityFunction) (p : Parameters) : Field :=
  evaluate (4*A) p.2 + sigma p.1 (WallDiagonal.outer (ρ p.1 p.2))
    (WallDiagonal.inner (ρ p.1 p.2))

theorem observedTotal_field (ρ : DensityFunction) (p : Parameters) :
    observedTotal ρ p = evaluate (4*A) p.2 +
      WallObservation.field hs p.1 (ρ p.1 p.2) := rfl

theorem observation_radius : |a| * Real.exp (2*L) < 4*A := by
  rw [abs_of_pos ha]
  exact h4A

theorem observation_end : T ∈ Icc (0 : ℝ) (2*L) := right_mem_Icc.mpr hT.le

/-- Converting the combined reading to the terminal observation needed by
the projected equation only uses the actual near-base field formula. -/
theorem outerData_of_readings (w : WallProblem V) (ρ : DensityFunction)
    (h : Readings L a s w.v₀ (observedTotal ρ))
    (hwL : w.L = L) (hwa : w.a = a) (hws : w.s = s)
    (hJ : w.J = (evaluate (4*A)).restrictScalars ℝ)
    (hσ : ∀ᶠ p in 𝓝 ((0 : Space),w.v₀), w.σ p.1 p.2 =
      sigma p.1 (WallDiagonal.outer (ρ p.1 p.2)) (WallDiagonal.inner (ρ p.1 p.2))) :
    w.OuterData := by
  change Readings w.L w.a w.s w.v₀ w.total
  rw [hwL, hwa, hws]
  apply h.congr
  filter_upwards [hσ] with p hp
  funext X
  rw [WallProblem.total, hJ, hp]
  rfl

/-- The value is available at full order s. The total slope is used only
through its scalar Fourier coefficients. -/
theorem center_readings (ρ : DensityFunction) (v₀ : V)
    {J : Parameters → ℤ → ℂ} {S : Parameters → EndpointAlg s}
    {D : Parameters → EndpointAlg 5}
    (hS : AnalyticAt ℝ S (0,v₀))
    (hJ : ∀ n, AnalyticAt ℝ (fun p => J p n) (0,v₀)) (hD : AnalyticAt ℝ D (0,v₀))
    (hj : ∀ᶠ p in 𝓝 ((0 : Space),v₀), ∀ n, J p n =
      WallModes.mode (WarpPullback.Ux a (WarpCylinder.coeff L s p.1)
        (evaluate (4*A) p.2)) n T)
    (hσ : ∀ᶠ p in 𝓝 ((0 : Space),v₀), ∀ θ,
      AnalyticAt ℝ (WallObservation.field hs p.1 (ρ p.1 p.2))
        (WallSolution.point L a s p.1 T θ) ∧
      EndpointAlg.eval s θ (S p) =
        WallObservation.field hs p.1 (ρ p.1 p.2) (WallSolution.point L a s p.1 T θ) ∧
      EndpointAlg.eval 5 θ (D p) = WarpPullback.Ux a (WarpCylinder.coeff L s p.1)
        (WallObservation.field hs p.1 (ρ p.1 p.2)) T θ) :
    Readings L a s v₀ (observedTotal ρ) := by
  have ht : Tendsto (fun p : Parameters => p.1) (𝓝 (0,v₀)) (𝓝 0) :=
    continuous_fst.continuousAt
  refine combine hL hs observation_radius v₀ (J := J)
    (σ := fun p => WallObservation.field hs p.1 (ρ p.1 p.2))
    (IncidentEndpoint.value_family_analytic hL.le s observation_radius v₀)
    hS hJ hD ?_ hj hσ
  filter_upwards [ht.eventually (IncidentEndpoint.value_val hL.le s observation_end
    observation_radius)] with p hp
  exact hp p.2

/-- The two source distributions are coupled by the same density. Their
off-surface values and radial derivatives are evaluated on the physical
outer contour, at the actual order used by the implicit problem. -/
theorem readings_of_incident_slope (ρ : DensityFunction) (v₀ : V)
    (hρ : AnalyticAt ℝ (fun p : Parameters => ρ p.1 p.2) (0,v₀))
    {J : Parameters → ℤ → ℂ}
    (hJ : ∀ n, AnalyticAt ℝ (fun p => J p n) (0,v₀))
    (hj : ∀ᶠ p in 𝓝 ((0 : Space),v₀), ∀ n, J p n =
      WallModes.mode (WarpPullback.Ux a (WarpCylinder.coeff L s p.1)
        (evaluate (4*A) p.2)) n T) :
    Readings L a s v₀ (observedTotal ρ) := by
  let F := fun p : Parameters => (p.1, ρ p.1 p.2)
  have hF : AnalyticAt ℝ F (0,v₀) :=
    ((ContinuousLinearMap.fst ℝ Space V).analyticAt ((0 : Space),v₀)).prod hρ
  have hv := (RemoteWall.value_analytic (q := 5) hs (ρ 0 v₀)).comp (f := F)
    (x := (0,v₀)) hF
  have hd := (RemoteWall.slope_analytic (q := 5) hs (ρ 0 v₀)).comp (f := F)
    (x := (0,v₀)) hF
  refine center_readings ρ v₀ (J := J) hv hJ hd hj ?_
  exact hF.continuousAt.tendsto.eventually (RemoteWall.eventually_data (q := 5) hs (ρ 0 v₀))

/-- All angular slopes are recovered from the differentiated regular
incident series and the two true layer potentials. No slope hypothesis is
part of this theorem. -/
theorem readings_joint (ρ : DensityFunction) (v₀ : V)
    (hρ : AnalyticAt ℝ (fun p : Parameters => ρ p.1 p.2) (0,v₀)) :
    Readings L a s v₀ (observedTotal ρ) := by
  let J := fun (p : Parameters) n =>
    IncidentSlope.slope (4*A) a observation_end hs n p.1 p.2
  have hJ : ∀ n, AnalyticAt ℝ (fun p => J p n) (0,v₀) :=
    fun n => IncidentSlope.slope_family_analytic observation_end hs observation_radius n v₀
  refine readings_of_incident_slope ρ v₀ hρ (J := J) hJ ?_
  have ht : Tendsto (fun p : Parameters => p.1) (𝓝 (0,v₀)) (𝓝 0) :=
    continuous_fst.continuousAt
  filter_upwards [ht.eventually (IncidentSlope.slope_val observation_end hs
    observation_radius)] with p hp
  exact hp p.2


theorem readings (ρ : DensityFamily) (hρ : AnalyticAt ℝ ρ 0) (v₀ : V) :
    Readings L a s v₀ (observedTotal (fun g v => ρ g v)) := by
  apply readings_joint
  exact IncidentEndpoint.analytic_apply
    (hρ.comp (f := fun p : Parameters => p.1) (x := (0,v₀))
      ((ContinuousLinearMap.fst ℝ Space V).analyticAt (0,v₀)))
    ((ContinuousLinearMap.snd ℝ Space V).analyticAt (0,v₀))

/-- The source formula may hold only in the germ at the reference pair. -/
theorem outerData_eventually (w : WallProblem V) (ρ : DensityFamily)
    (hρ : AnalyticAt ℝ ρ 0)
    (hwL : w.L = L) (hwa : w.a = a) (hws : w.s = s)
    (hJ : w.J = (evaluate (4*A)).restrictScalars ℝ)
    (hσ : ∀ᶠ p in 𝓝 ((0 : Space),w.v₀), w.σ p.1 p.2 =
      sigma p.1 (WallDiagonal.outer (ρ p.1 p.2)) (WallDiagonal.inner (ρ p.1 p.2))) :
    w.OuterData :=
  outerData_of_readings w (fun g v => ρ g v) (readings ρ hρ w.v₀) hwL hwa hws hJ hσ

/-- The physical terminal observations for the chosen double source
representation. This conclusion plugs into `WallProblem.residual_laws_bessel`. -/
theorem outerData (w : WallProblem V) (ρ : DensityFamily) (hρ : AnalyticAt ℝ ρ 0)
    (hwL : w.L = L) (hwa : w.a = a) (hws : w.s = s)
    (hJ : w.J = (evaluate (4*A)).restrictScalars ℝ)
    (hσ : ∀ g v, w.σ g v =
      sigma g (WallDiagonal.outer (ρ g v)) (WallDiagonal.inner (ρ g v))) :
    w.OuterData :=
  outerData_eventually w ρ hρ hwL hwa hws hJ (Eventually.of_forall (fun p => hσ p.1 p.2))

/-- The central solver may be treated purely as a real-linear operator
on the complex incident coefficients. -/
theorem outerData_real (w : WallProblem V) (ρ : Space → V →L[ℝ] LogCircleL2)
    (hρ : AnalyticAt ℝ ρ 0)
    (hwL : w.L = L) (hwa : w.a = a) (hws : w.s = s)
    (hJ : w.J = (evaluate (4*A)).restrictScalars ℝ)
    (hσ : ∀ g v, w.σ g v =
      sigma g (WallDiagonal.outer (ρ g v)) (WallDiagonal.inner (ρ g v))) :
    w.OuterData := by
  have h : AnalyticAt ℝ (fun p : Parameters => ρ p.1 p.2) (0,w.v₀) :=
    ((ContinuousLinearMap.apply ℝ LogCircleL2 (E := V)).analyticAt_bilinear _).comp₂
      ((ContinuousLinearMap.snd ℝ Space V).analyticAt (0,w.v₀))
      (hρ.comp (f := fun p : Parameters => p.1) (x := (0,w.v₀))
        ((ContinuousLinearMap.fst ℝ Space V).analyticAt (0,w.v₀)))
  exact outerData_of_readings w (fun g v => ρ g v)
    (readings_joint (fun g v => ρ g v) w.v₀ h) hwL hwa hws hJ
    (Eventually.of_forall (fun p => hσ p.1 p.2))

/-- Direct interface for the real-linear formulation of the source solve. -/
theorem outerData_solve (w : WallProblem V)
    (input : Space → V →L[ℝ] CircleSelf.Trace) (hi : AnalyticAt ℝ input 0)
    (hwL : w.L = L) (hwa : w.a = a) (hws : w.s = s)
    (hJ : w.J = (evaluate (4*A)).restrictScalars ℝ)
    (hσ : ∀ g v, w.σ g v = WallSolve.layer L s g (WallSolve.solve hL.le hs input g v)) :
    w.OuterData := by
  refine outerData_real w (WallSolve.solve hL.le hs input) (WallSolve.solve_analytic hL.le hs hi)
    hwL hwa hws hJ ?_
  intro g v
  rw [hσ, WallSolve.layer_eq hL.le hs]

end CenterParameters
end FPW

end
