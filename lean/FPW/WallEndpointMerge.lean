import FPW.WallEndpointTrace
import FPW.WallProblemPhi
import FPW.IncidentAngularRegular
import FPW.IncidentEndpointDecay

/-!
# Merging the endpoint observations of the two physical fields

The values are added in the full Sobolev algebra. The shape derivative in
the radial direction costs one angular order. Only scalar Fourier readings
of these slopes are used by the mixed inverse.
-/

noncomputable section

namespace FPW

open Set Filter Topology ModeBanach

namespace EndpointAlg

def coeffCLM (q : ℕ) [NeZero q] (n : ℤ) : EndpointAlg q →L[ℝ] ℂ :=
  (stripBracket n ^ q)⁻¹ • ((lp.evalCLM ℝ (fun _ : ℤ => ℂ) 2 n).comp
    ((toEndpoint q).restrictScalars ℝ))

theorem coeffCLM_apply {q : ℕ} [NeZero q] (n : ℤ) (U : EndpointAlg q) :
    coeffCLM q n U = coeff U n := rfl

theorem analyticAt_coeff {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {p : P} {q : ℕ} [NeZero q] {U : P → EndpointAlg q} (h : AnalyticAt ℝ U p) (n : ℤ) :
    AnalyticAt ℝ (fun y => coeff (U y) n) p :=
  ((coeffCLM q n).analyticAt _).comp h

end EndpointAlg

namespace WallEndpointMerge

open RegularInput

abbrev Parameters := Space × V

/-- Exact physical endpoint observations, presented independently of the
extension chosen for the projected map away from the base. -/
def Readings (L a : ℝ) (q : ℕ) (v₀ : V) (F : Parameters → Field) : Prop :=
  ∃ z : Parameters → StripEndpoint, AnalyticAt ℝ z (0,v₀) ∧
    (∀ᶠ p in 𝓝 ((0 : Space), v₀), StripPacked.endpoint q (z p) = fun n =>
      WallModes.mode (WarpPullback.U a (WarpCylinder.coeff L q p.1) (F p)) n (2*L)) ∧
    ∀ n, AnalyticAt ℝ (fun p : Parameters =>
      WallModes.mode (WarpPullback.Ux a (WarpCylinder.coeff L q p.1) (F p)) n (2*L)) (0,v₀)

/-- The three inputs to the cylindrical part of `WallProblem.residual_laws`. -/
theorem of_readings (w : WallProblem V) (h : Readings w.L w.a w.s w.v₀ w.total) :
    ∃ z : Parameters → StripEndpoint, AnalyticAt ℝ z (0,w.v₀) ∧
      (∀ᶠ p in 𝓝 ((0 : Space),w.v₀), StripPacked.endpoint w.s (z p) =
        fun n => w.u p n (2*w.L)) ∧
      ∀ n, AnalyticAt ℝ (fun p => w.du p n (2*w.L)) (0,w.v₀) :=
  h

variable {L a R : ℝ} {q r : ℕ} [NeZero q] [NeZero r]

omit [NeZero q] in
private theorem slope_add {F G : Field} {g : Space} (n : ℤ)
    (hF : ∀ θ, DifferentiableAt ℝ F (WallSolution.point L a q g (2*L) θ))
    (hc : Continuous (WarpPullback.Ux a (WarpCylinder.coeff L q g) F (2*L)))
    {Z : EndpointAlg r}
    (hG : ∀ θ, AnalyticAt ℝ G (WallSolution.point L a q g (2*L) θ) ∧
      EndpointAlg.eval r θ Z = WarpPullback.Ux a (WarpCylinder.coeff L q g) G (2*L) θ) :
    WallModes.mode (WarpPullback.Ux a (WarpCylinder.coeff L q g) (F + G)) n (2*L) =
      WallModes.mode (WarpPullback.Ux a (WarpCylinder.coeff L q g) F) n (2*L) +
      EndpointAlg.coeff Z n := by
  let c := WarpCylinder.coeff L q g
  have he : WarpPullback.Ux a c (F + G) (2*L) = fun θ =>
      WarpPullback.Ux a c F (2*L) θ + EndpointAlg.eval r θ Z := by
    funext θ
    rw [(hG θ).2]
    unfold WarpPullback.Ux
    have hf : DifferentiableAt ℝ F (WarpPullback.pos a c (2*L) θ) := hF θ
    have hg : DifferentiableAt ℝ G (WarpPullback.pos a c (2*L) θ) := (hG θ).1.differentiableAt
    rw [fderiv_add hf hg, add_apply]
  rw [WallModes.mode, he, RegularFourier.mean_add n hc (EndpointAlg.continuous_eval Z),
    EndpointAlg.mean_eval]
  rfl

/-- The mixed inverse receives the complex sum in full precision. The
scattered slope can be represented at a different positive order. -/
theorem combine (hL : 0 < L) (hq : 4 ≤ q) (hr : |a| * Real.exp (2*L) < R) (v₀ : V)
    {I S : Parameters → EndpointAlg q} {J : Parameters → ℤ → ℂ}
    {D : Parameters → EndpointAlg r} {σ : Parameters → Field}
    (hI : AnalyticAt ℝ I (0,v₀)) (hS : AnalyticAt ℝ S (0,v₀))
    (hJ : ∀ n, AnalyticAt ℝ (fun p => J p n) (0,v₀)) (hD : AnalyticAt ℝ D (0,v₀))
    (hi : ∀ᶠ p in 𝓝 ((0 : Space),v₀), ∀ θ, EndpointAlg.eval q θ (I p) =
      evaluate R p.2 (WallSolution.point L a q p.1 (2*L) θ))
    (hj : ∀ᶠ p in 𝓝 ((0 : Space),v₀), ∀ n, J p n =
      WallModes.mode (WarpPullback.Ux a (WarpCylinder.coeff L q p.1) (evaluate R p.2)) n (2*L))
    (hs : ∀ᶠ p in 𝓝 ((0 : Space),v₀), ∀ θ,
      AnalyticAt ℝ (σ p) (WallSolution.point L a q p.1 (2*L) θ) ∧
      EndpointAlg.eval q θ (S p) = σ p (WallSolution.point L a q p.1 (2*L) θ) ∧
      EndpointAlg.eval r θ (D p) = WarpPullback.Ux a (WarpCylinder.coeff L q p.1) (σ p) (2*L) θ) :
    Readings L a q v₀ (fun p => evaluate R p.2 + σ p) := by
  let z := fun p => EndpointAlg.toEndpoint q (I p + S p)
  have hz : AnalyticAt ℝ z (0,v₀) :=
    (((EndpointAlg.toEndpoint q).restrictScalars ℝ).analyticAt _).comp (hI.fun_add hS)
  refine ⟨z, hz, ?_, ?_⟩
  · filter_upwards [hi, hs] with p hp hσ
    apply EndpointAlg.endpoint_mode
    intro θ
    rw [map_add, hp θ, (hσ θ).2.1]
    rfl
  · intro n
    have ht : Tendsto (fun p : Parameters => p.1) (𝓝 (0,v₀)) (𝓝 0) :=
      continuous_fst.continuousAt
    have hx : 2*L ∈ Icc 0 (2*L) := right_mem_Icc.mpr (by positivity)
    have hdiff := ht.eventually (IncidentAngular.field_differentiable hx hq hr)
    have hcont := ht.eventually (IncidentAngular.field_radial_continuous hx hq hr)
    apply ((hJ n).fun_add (EndpointAlg.analyticAt_coeff hD n)).congr
    filter_upwards [hj, hs, hdiff, hcont] with p hp hσ hd hc
    rw [hp n]
    exact (slope_add (L := L) (a := a) (q := q) (g := p.1)
      (F := evaluate R p.2) (G := σ p) (Z := D p) n (hd p.2) (hc p.2)
      (fun θ => ⟨(hσ θ).1, (hσ θ).2.2⟩)).symm

/-- A density operator analytic at the circle gives the joint shape and
incident dependence required by the double layer of sources. -/
theorem density_pair_analytic (ρ : Space → V →L[ℂ] LogCircleL2) (v₀ : V)
    (hρ : AnalyticAt ℝ ρ 0) :
    AnalyticAt ℝ (fun p : Parameters => (p.1, ρ p.1 p.2)) (0,v₀) := by
  have hfst := (ContinuousLinearMap.fst ℝ Space V).analyticAt ((0 : Space),v₀)
  have hsnd := (ContinuousLinearMap.snd ℝ Space V).analyticAt ((0 : Space),v₀)
  exact hfst.prod (IncidentEndpoint.analytic_apply (hρ.comp (f := fun p : Parameters => p.1) (x := (0,v₀)) hfst) hsnd)

end WallEndpointMerge
end FPW

end
