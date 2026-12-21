import FPW.RemoteLayer

/-!
# Spatial derivative of the far endpoint trace

For each angle evaluation has a right inverse on constant modes. A
pointwise germ of a layer potential is therefore a restriction of its
analytic endpoint representation, and its spatial derivative is the
evaluation of the shape derivative in the first coordinate.
-/

noncomputable section
namespace FPW.RemoteLayer
open Filter Set MeasureTheory EndpointAlg
open scoped Topology

section Scalar

variable {q : ℕ} [NeZero q] {F : EndpointAlg q → EndpointAlg q} {X : EndpointAlg q}
  {g : ℂ → ℂ} {θ : ℝ}

theorem eval_liftPoint (q : ℕ) [NeZero q] (θ : ℝ) (z : ℂ) :
    eval q θ (liftPoint q z) = z := by
  exact (eval q θ).commutes z

/-- A scalar spatial germ can be obtained by lifting the increment to
the constant Fourier mode. -/
theorem analytic_of_eval (hF : AnalyticAt ℝ F X)
    (he : ∀ᶠ W in 𝓝 X, eval q θ (F W) = g (eval q θ W)) :
    AnalyticAt ℝ g (eval q θ X) := by
  let W := fun z : ℂ => X + liftPoint q (z - eval q θ X)
  have hW : AnalyticAt ℝ W (eval q θ X) := by
    have ht : AnalyticAt ℝ (fun z : ℂ => z - eval q θ X) (eval q θ X) :=
      analyticAt_id.sub analyticAt_const
    have hl := ((liftPoint q).restrictScalars ℝ).analyticAt ((eval q θ X) - eval q θ X)
    exact analyticAt_const.add (hl.comp (f := fun z : ℂ => z - eval q θ X) ht)
  have hX : W (eval q θ X) = X := by simp [W]
  have hp : AnalyticAt ℝ F (W (eval q θ X)) := hX.symm ▸ hF
  have ht := hW.continuousAt.tendsto
  rw [hX] at ht
  have hU := (((evalCLM q θ).restrictScalars ℝ).analyticAt _).comp (hp.comp hW)
  apply hU.congr
  filter_upwards [ht.eventually he] with z hz
  change eval q θ (F (W z)) = g z
  rw [hz]
  unfold W
  rw [map_add, eval_liftPoint, add_sub_cancel]

theorem fderiv_eval (hF : AnalyticAt ℝ F X)
    (he : ∀ᶠ W in 𝓝 X, eval q θ (F W) = g (eval q θ W)) (V : EndpointAlg q) :
    eval q θ (fderiv ℝ F X V) = fderiv ℝ g (eval q θ X) (eval q θ V) := by
  let e := (evalCLM q θ).restrictScalars ℝ
  have hg := analytic_of_eval hF he
  have hl := e.hasFDerivAt.comp X hF.differentiableAt.hasFDerivAt
  have hr := hg.differentiableAt.hasFDerivAt.comp X e.hasFDerivAt
  have h : (e ∘ F) =ᶠ[𝓝 X] (g ∘ e) := he
  have ht := (hl.congr_of_eventuallyEq h.symm).unique hr
  exact congrArg (fun L : EndpointAlg q →L[ℝ] ℂ => L V) ht

end Scalar

section Layer

open BoundedContinuousFunction

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
  [OpensMeasurableSpace α] [SecondCountableTopology α]

def slope (q : ℕ) [NeZero q] (μ : Measure α) [IsFiniteMeasure μ]
    (R : ℝ) (Y : α →ᵇ ℂ) (p : Inputs q μ) (V : EndpointAlg q) : EndpointAlg q :=
  fderiv ℝ (layer q μ R Y) p (V, 0, 0)

variable {μ : Measure α} [IsFiniteMeasure μ] {R : ℝ} {Y : α →ᵇ ℂ}

theorem slope_analytic (q : ℕ) [NeZero q] (h : ‖Y‖ < R) (ρ : Lp ℂ 2 μ)
    (V : EndpointAlg q) :
    AnalyticAt ℝ (fun t : Inputs q μ × EndpointAlg q => slope q μ R Y t.1 t.2)
      ((mode q 1 R, Y, ρ), V) := by
  let p : Inputs q μ := (mode q 1 R, Y, ρ)
  have hd := (layer_analytic q h ρ).fderiv.comp (x := (p,V))
    (f := fun t : Inputs q μ × EndpointAlg q => t.1)
    ((ContinuousLinearMap.fst ℝ (Inputs q μ) (EndpointAlg q)).analyticAt (p,V))
  have hv : AnalyticAt ℝ (fun t : Inputs q μ × EndpointAlg q =>
      ((t.2, 0, 0) : Inputs q μ)) (p,V) :=
    ((ContinuousLinearMap.inl ℝ (EndpointAlg q) ((α →ᵇ ℂ) × Lp ℂ 2 μ)).analyticAt V).comp
      ((ContinuousLinearMap.snd ℝ _ _).analyticAt (p,V))
  exact ((ContinuousLinearMap.apply ℝ (EndpointAlg q) (E := Inputs q μ)).analyticAt_bilinear _).comp
    (hv.prod hd)

theorem eventually_slope_data (q : ℕ) [NeZero q] (h : ‖Y‖ < R) (ρ : Lp ℂ 2 μ) :
    ∀ᶠ p : Inputs q μ in 𝓝 (mode q 1 R, Y, ρ), ∀ θ : ℝ,
      AnalyticAt ℝ (layerField μ p.2.1 p.2.2 physicalH0) (eval q θ p.1) ∧
      ∀ V : EndpointAlg q, eval q θ (slope q μ R Y p V) =
        fderiv ℝ (layerField μ p.2.1 p.2.2 physicalH0) (eval q θ p.1) (eval q θ V) := by
  obtain ⟨s, hs, hu⟩ := (layer_analytic q h ρ).exists_mem_nhds_analyticOnNhd
  filter_upwards [hs, (eventually_layer_eval q h ρ).eventually_nhds] with p hp he θ
  let j : EndpointAlg q → Inputs q μ := fun W => (W, p.2)
  have hj : AnalyticAt ℝ j p.1 := analyticAt_id.prod analyticAt_const
  have ha := hu p hp
  have hF : AnalyticAt ℝ (layer q μ R Y ∘ j) p.1 := ha.comp (f := j) hj
  have he' : ∀ᶠ W in 𝓝 p.1, eval q θ ((layer q μ R Y ∘ j) W) =
      layerField μ p.2.1 p.2.2 physicalH0 (eval q θ W) := by
    have hj' : Tendsto j (𝓝 p.1) (𝓝 p) := hj.continuousAt.tendsto
    filter_upwards [hj'.eventually he] with W hw
    exact hw θ
  refine ⟨analytic_of_eval hF he', fun V => ?_⟩
  have hd := fderiv_eval hF he' V
  have hdj : HasFDerivAt j (ContinuousLinearMap.inl ℝ _ _) p.1 :=
    (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
  rw [(ha.differentiableAt.hasFDerivAt.comp p.1 hdj).fderiv] at hd
  exact hd

theorem eventually_slope_eval (q : ℕ) [NeZero q] (h : ‖Y‖ < R) (ρ : Lp ℂ 2 μ) :
    ∀ᶠ p : Inputs q μ in 𝓝 (mode q 1 R, Y, ρ), ∀ θ : ℝ, ∀ V : EndpointAlg q,
      eval q θ (slope q μ R Y p V) =
        fderiv ℝ (layerField μ p.2.1 p.2.2 physicalH0) (eval q θ p.1) (eval q θ V) :=
  (eventually_slope_data q h ρ).mono fun _ hp θ => (hp θ).2

end Layer

end FPW.RemoteLayer
