import FPW.IncidentCurve
import FPW.WallJet
import FPW.IncidentWallBasis

/-!
Incoming data on the moving inner wall in the trace space used by the
actual single layer. The angular derivative is taken along the moving
wall. The two entries of the jet describe the same function.
-/
noncomputable section
namespace FPW.IncidentRead
open RegularInput ModeBanach WallSolve CircleSelf BoundedContinuousFunction Metric Filter
open scoped Topology Real

variable {L R a : ℝ} {s : ℕ}

def liftValue : B →L[ℂ] Trace := angularTrace.comp (.inl ℂ B B)
def liftSlope : B →L[ℂ] Trace := angularTrace.comp (.inr ℂ B B)

def liftOp (T : B →L[ℂ] Trace) : (V →L[ℂ] B) →L[ℝ] (V →L[ℂ] Trace) :=
  ((ContinuousLinearMap.compL ℂ V B Trace) T).restrictScalars ℝ

private theorem lift_analytic (T : B →L[ℂ] Trace) (p : V →L[ℂ] B) :
    AnalyticAt ℝ (liftOp T) p :=
  ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := V →L[ℂ] B) (F := V →L[ℂ] Trace)
    (liftOp T) p

open IncidentWallBasis (X X' inner_mem)
def incoming (R a : ℝ) (hL : 0 ≤ L) (hs : 4 ≤ s) (g : Space) : V →L[ℂ] Trace :=
  liftOp liftValue (onCurve R (X a (inner_mem hL) hs g)) +
  liftOp liftSlope (gradient R (X a (inner_mem hL) hs g) (X' a (inner_mem hL) hs g))

theorem incoming_apply (R a : ℝ) (hL : 0 ≤ L) (hs : 4 ≤ s) (g : Space) (v : V) :
    incoming R a hL hs g v = angularTrace
      (onCurve R (X a (inner_mem hL) hs g) v,
       gradient R (X a (inner_mem hL) hs g) (X' a (inner_mem hL) hs g) v) := by
  change angularTrace (_, (0:B)) + angularTrace ((0:B), _) = _
  rw [← map_add,Prod.mk_add_mk,add_zero,zero_add]
  rfl

theorem inner_bound (ha : 0 < a) (hr : a < R) (hL : 0 ≤ L) (hs : 4 ≤ s) :
    ‖X a (inner_mem hL) hs 0‖ < R := by
  rw [IncidentWallBasis.X,map_zero,add_zero]
  exact (IncidentWallBasis.base_norm a 0).trans_lt (by rwa [abs_of_pos ha,Real.exp_zero,mul_one])

theorem analytic_value (ha : 0 < a) (hr : a < R) (hL : 0 ≤ L) (hs : 4 ≤ s) :
    AnalyticAt ℝ (fun g => liftOp liftValue (onCurve R (X a (inner_mem hL) hs g))) 0 := by
  have hx := inner_bound ha hr hL hs
  have h₁ := IncidentWallBasis.X_analyticAt a (inner_mem hL) hs 0
  have h₃ : AnalyticAt ℝ (fun g => onCurve R (X a (inner_mem hL) hs g)) 0 :=
    (onCurve_analytic hx).comp (f := X a (inner_mem hL) hs) h₁
  exact (lift_analytic liftValue _).comp h₃

theorem analytic_slope (ha : 0 < a) (hr : a < R) (hL : 0 ≤ L) (hs : 4 ≤ s) :
    AnalyticAt ℝ (fun g => liftOp liftSlope (gradient R (X a (inner_mem hL) hs g)
       (X' a (inner_mem hL) hs g))) 0 := by
  have hx := inner_bound ha hr hL hs
  have h₁ := IncidentWallBasis.X_analyticAt a (inner_mem hL) hs 0
  have h₂ := IncidentWallBasis.X'_analyticAt a (inner_mem hL) hs 0
  have h₄ : AnalyticAt ℝ (fun g => gradient R (X a (inner_mem hL) hs g)
      (X' a (inner_mem hL) hs g)) 0 :=
    (gradient_analytic hx (X' a (inner_mem hL) hs 0)).comp
      (f := fun g => (X a (inner_mem hL) hs g, X' a (inner_mem hL) hs g)) (h₁.prod h₂)
  exact (lift_analytic liftSlope _).comp h₄

theorem incoming_analytic (ha : 0 < a) (hr : a < R) (hL : 0 ≤ L) (hs : 4 ≤ s) :
    AnalyticAt ℝ (incoming R a hL hs) 0 :=
  (analytic_value ha hr hL hs).add (analytic_slope ha hr hL hs)

theorem curve_hasDerivAt {X D : B} (hX : ‖X‖ < R) (v : V) (t : ℝ)
    (ht : HasDerivAt X (D t) t) :
    HasDerivAt (onCurve R X v) (gradient R X D v t) t := by
  have hm : X t ∈ ball (0:ℂ) R := mem_ball_zero_iff.mpr ((norm_coe_le_norm X t).trans_lt hX)
  have h := ((evaluate_helmholtz R v).1.contDiffAt
    (isOpen_ball.mem_nhds hm)).differentiableAt (by norm_num)
  rw [gradient_val hX]
  exact (h.hasFDerivAt.comp_hasDerivAt t ht).congr_of_eventuallyEq
    (Eventually.of_forall (onCurve_val hX v))

theorem incoming_ae (ha : 0 < a) (hr : a < R) (hL : 0 ≤ L) (hs : 4 ≤ s) :
    ∀ᶠ g in 𝓝 (0 : Space), ∀ v, CircleSelf.trace (incoming R a hL hs g v) =ᵐ[logCircleMeasure]
      fun t => RegularInput.evaluate R v (IncidentWallBasis.y a hL hs g t) := by
  have hc := (IncidentWallBasis.X_analyticAt a (inner_mem hL) hs 0).continuousAt
  filter_upwards [hc.norm.eventually (gt_mem_nhds (inner_bound ha hr hL hs))] with g hg v
  have hx : ‖X a (inner_mem hL) hs g‖ < R := hg
  rw [incoming_apply]
  refine (angularTrace_ae (fun t => curve_hasDerivAt hx v t
    (IncidentWallBasis.X_hasDerivAt a (inner_mem hL) hs g t)) ?_).trans ?_
  · have hp := IncidentWallBasis.y_real a hL hs g (2*π)
    have hp₀ := IncidentWallBasis.y_real a hL hs g 0
    rw [AddCircle.coe_period] at hp
    rw [AddCircle.coe_zero] at hp₀
    rw [onCurve_val hx,onCurve_val hx,← hp,← hp₀]
  · filter_upwards with t
    have h := IncidentWallBasis.y_real a hL hs g (angle t)
    rw [coe_angle] at h
    rw [onCurve_val hx,h]

end FPW.IncidentRead
