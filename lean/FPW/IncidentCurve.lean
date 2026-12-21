import FPW.IncidentRead
import FPW.RegularHelmholtz

/-!
Bounded parametrizations inside the fixed ball. The derivative in a
curve direction is the physical directional derivative pointwise.
-/
noncomputable section
namespace FPW.IncidentRead
open RegularInput RegularLift BoundedContinuousFunction Metric Filter
open scoped Topology
abbrev B := ℝ →ᵇ ℂ

def onCurve (R : ℝ) (X : B) : V →L[ℂ] B := read R X (star X)

variable {R : ℝ} {X : B}

private theorem bound (hX : ‖X‖ < R) : Decays ((R:ℂ)⁻¹ • X) := by
  have hr : 0 < R := (norm_nonneg _).trans_lt hX
  apply decays_of_norm_lt_one
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,inv_mul_lt_iff₀ hr,
    mul_one]
  exact hX

theorem onCurve_val (hX : ‖X‖ < R) (v : V) (t : ℝ) :
    onCurve R X v t = RegularInput.evaluate R v (X t) := by
  have hs : ‖star X‖ < R := by rwa [norm_star]
  exact read_val ((norm_nonneg _).trans_lt hX) (bound hX) (bound hs)
    (evalCLM ℂ t) rfl (fun _ _ => rfl) rfl ((norm_coe_le_norm X t).trans_lt hX) v

theorem onCurve_analytic (hX : ‖X‖ < R) :
    AnalyticAt ℝ (onCurve R) X := by
  have hs : ‖star X‖ < R := by rwa [norm_star]
  have h : AnalyticAt ℝ (fun Z : B => star Z) X :=
    (starL ℝ (A := B)).toContinuousLinearMap.analyticAt X
  have i : AnalyticAt ℝ (fun Z : B => Z) X := analyticAt_id
  exact ((read_analytic (bound hX) (bound hs)).restrictScalars (𝕜 := ℝ)).comp
    (f := fun Z : B => (Z, star Z)) (x := X) (i.prod h)

def gradient (R : ℝ) (X D : B) : V →L[ℂ] B :=
  fderiv ℝ (onCurve R) X D

private theorem der_eval {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : B → F} (h : AnalyticAt ℝ f X) (D : B) :
    AnalyticAt ℝ (fun p : B × B => fderiv ℝ f p.1 p.2) (X,D) := by
  have h₁ := h.fderiv.comp (x := (X,D)) (f := fun p : B × B => p.1)
    ((ContinuousLinearMap.fst ℝ B B).analyticAt _)
  have h₂ := (ContinuousLinearMap.snd ℝ B B).analyticAt (X,D)
  exact ((ContinuousLinearMap.apply ℝ (E := B) F).analyticAt_bilinear _).comp (h₂.prod h₁)

theorem gradient_analytic (hX : ‖X‖ < R) (D : B) :
    AnalyticAt ℝ (fun p : B × B => gradient R p.1 p.2) (X,D) :=
  der_eval (onCurve_analytic hX) D

theorem gradient_val (hX : ‖X‖ < R) (D : B) (v : V) (t : ℝ) :
    gradient R X D v t = fderiv ℝ (RegularInput.evaluate R v) (X t) (D t) := by
  let E : B →L[ℝ] ℂ := evalCLM ℝ t
  let F := E.comp ((ContinuousLinearMap.apply ℂ B v).restrictScalars ℝ)
  have hv : DifferentiableAt ℝ (RegularInput.evaluate R v) (E X) := by
    have hmem : E X ∈ ball (0:ℂ) R :=
      mem_ball_zero_iff.mpr ((norm_coe_le_norm X t).trans_lt hX)
    exact ((evaluate_helmholtz R v).1.contDiffAt
      (isOpen_ball.mem_nhds hmem)).differentiableAt (by norm_num)
  have he : F ∘ onCurve R =ᶠ[𝓝 X] RegularInput.evaluate R v ∘ E := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hX)] with Y hY
    exact onCurve_val (mem_ball_zero_iff.mp hY) v t
  have h₁ := F.hasFDerivAt.comp X (onCurve_analytic hX).differentiableAt.hasFDerivAt
  have h₂ := hv.hasFDerivAt.comp X E.hasFDerivAt
  exact congrArg (fun G : B →L[ℝ] ℂ => G D) (h₁.fderiv.symm.trans
    ((he.fderiv_eq (𝕜 := ℝ)).trans h₂.fderiv))

end FPW.IncidentRead
