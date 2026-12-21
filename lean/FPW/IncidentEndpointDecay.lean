import FPW.IncidentPower
import FPW.WallEndpointTrace

/-!
# A neighborhood of the circular affine chart in the endpoint algebra

The estimates are made before pointwise evaluation, in the full Sobolev
norm of the endpoint algebra. Both conjugate axes use the same neighborhood.
-/

noncomputable section

namespace FPW.IncidentEndpoint

open Filter Set Topology EndpointAlg RegularLift ModeBanach

variable {L R a x : ℝ} {q : ℕ} [NeZero q]

def axis (hL : 0 ≤ L) (q : ℕ) [NeZero q] (x a : ℝ) (g : Space) : EndpointAlg q :=
  shape q (2*L) x a (WallSolution.shapeMap hL q g)

theorem axis_analytic (hL : 0 ≤ L) (q : ℕ) [NeZero q] (x a : ℝ) (g : Space) :
    AnalyticAt ℝ (axis hL q x a) g :=
  (shape_analyticAt q _ _ _ _).comp ((WallSolution.shapeMap hL q).analyticAt g)

theorem axis_val (hL : 0 ≤ L) (q : ℕ) [NeZero q] (a : ℝ)
    (hx : x ∈ Icc 0 (2*L)) (g : Space) (θ : ℝ) :
    eval q θ (axis hL q x a g) = WallSolution.point L a q g x θ :=
  eval_shapeMap hL q x a g θ hx

def Good (R : ℝ) (U : EndpointAlg q) : Prop :=
  Decays ((R : ℂ)⁻¹ • U) ∧ Decays ((R : ℂ)⁻¹ • conjugate q U)

theorem axis_good (hL : 0 ≤ L) (q : ℕ) [NeZero q] (hr : |a| * Real.exp x < R) :
    Good R (axis hL q x a 0) := by
  have hn : ‖((a * Real.exp x : ℝ) : ℂ)‖ < R := by
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos x)]
  unfold Good axis
  rw [map_zero, conjugate_shape_zero, shape_zero]
  exact ⟨IncidentPower.scaled_mode q hn (Or.inl rfl), IncidentPower.scaled_mode q hn (Or.inr rfl)⟩

theorem Good.eventually {U : EndpointAlg q} (h : Good R U) : ∀ᶠ X in 𝓝 U, Good R X := by
  have hc : ContinuousAt (fun X : EndpointAlg q => (R : ℂ)⁻¹ • X) U :=
    continuousAt_const.smul continuousAt_id
  have hd : ContinuousAt (fun X : EndpointAlg q => (R : ℂ)⁻¹ • conjugate q X) U :=
    continuousAt_const.smul (conjugate q).continuous.continuousAt
  exact (hc.eventually h.1.eventually).and (hd.eventually h.2.eventually)

theorem axis_eventually (hL : 0 ≤ L) (q : ℕ) [NeZero q] (hr : |a| * Real.exp x < R) :
    ∀ᶠ g in 𝓝 (0 : Space), Good R (axis hL q x a g) :=
  (axis_analytic hL q x a 0).continuousAt.eventually (axis_good hL q hr).eventually

theorem Good.eval_lt {U : EndpointAlg q} (h : Good R U) (hR : 0 < R) (θ : ℝ) :
    ‖eval q θ U‖ < R :=
  IncidentPower.scaled_read_lt hR h.1 (evalCLM q θ) (map_one (eval q θ))
    (fun _ _ => map_mul (eval q θ) _ _)

theorem analytic_apply {A B E : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {F : E → A →L[ℂ] B} {u : E → A} (hF : AnalyticAt ℝ F p)
    (hu : AnalyticAt ℝ u p) : AnalyticAt ℝ (fun x => F x (u x)) p :=
  (((ContinuousLinearMap.apply ℂ B : A →L[ℂ] (A →L[ℂ] B) →L[ℂ] B).analyticAt_bilinear
    (u p, F p)).restrictScalars (𝕜 := ℝ)).comp₂ hu hF

end FPW.IncidentEndpoint
