import FPW.IncidentEndpointDecay
import FPW.IncidentRead

/-!
# Analytic incident traces in the endpoint algebra

The same construction applies to the intermediate contour and the two
ends. The neighborhood is independent of the incident coefficients and
of the angle at which the trace is read.
-/

noncomputable section

namespace FPW.IncidentEndpoint

open Filter Set Topology EndpointAlg RegularInput ModeBanach

variable {L R a x : ℝ} {q : ℕ} [NeZero q]

def onAxis (R : ℝ) (U : EndpointAlg q) : V →L[ℂ] EndpointAlg q :=
  IncidentRead.read R U (conjugate q U)

theorem Good.analytic {U : EndpointAlg q} (h : Good R U) :
    AnalyticAt ℝ (onAxis (q := q) R) U :=
  ((IncidentRead.read_analytic h.1 h.2).restrictScalars (𝕜 := ℝ)).comp₂
    (analyticAt_id (z := U)) ((conjugate q).analyticAt U)

theorem Good.onAxis_val {U : EndpointAlg q} (h : Good R U) (hR : 0 < R) (v : V) (θ : ℝ) :
    eval q θ (onAxis R U v) = evaluate R v (eval q θ U) :=
  IncidentRead.read_val hR h.1 h.2 (evalCLM q θ) (map_one (eval q θ))
    (fun _ _ => map_mul (eval q θ) _ _) (eval_conjugate q θ U) (h.eval_lt hR θ) v

def value (hL : 0 ≤ L) (q : ℕ) [NeZero q] (R x a : ℝ) (g : Space) : V →L[ℂ] EndpointAlg q :=
  onAxis R (axis hL q x a g)

theorem value_analytic (hL : 0 ≤ L) (q : ℕ) [NeZero q] (hr : |a| * Real.exp x < R) :
    AnalyticAt ℝ (value hL q R x a) 0 :=
  (axis_good hL q hr).analytic.comp (axis_analytic hL q x a 0)

theorem value_val (hL : 0 ≤ L) (q : ℕ) [NeZero q] (hx : x ∈ Icc 0 (2*L))
    (hr : |a| * Real.exp x < R) :
    ∀ᶠ g in 𝓝 (0 : Space), ∀ v θ,
      eval q θ (value hL q R x a g v) = evaluate R v (WallSolution.point L a q g x θ) := by
  have hR := lt_of_le_of_lt (by positivity : 0 ≤ |a| * Real.exp x) hr
  filter_upwards [axis_eventually hL q hr] with g hg v θ
  rw [value, hg.onAxis_val hR, axis_val hL q a hx g θ]

theorem value_endpoint (hL : 0 ≤ L) (q : ℕ) [NeZero q] (hx : x ∈ Icc 0 (2*L))
    (hr : |a| * Real.exp x < R) :
    ∀ᶠ g in 𝓝 (0 : Space), ∀ v,
      StripPacked.endpoint q (toEndpoint q (value hL q R x a g v)) =
        fun n => WallModes.mode (fun y t => evaluate R v (WallSolution.point L a q g y t)) n x := by
  filter_upwards [value_val hL q hx hr] with g hg v
  exact endpoint_mode _ (hg v)

theorem value_family_analytic (hL : 0 ≤ L) (q : ℕ) [NeZero q]
    (hr : |a| * Real.exp x < R) (v : V) :
    AnalyticAt ℝ (fun p : Space × V => value hL q R x a p.1 p.2) (0,v) :=
  analytic_apply ((value_analytic hL q hr).comp (x := ((0:Space),v))
    (f := fun p : Space × V => p.1)
    ((ContinuousLinearMap.fst ℝ Space V).analyticAt (0,v)))
      ((ContinuousLinearMap.snd ℝ Space V).analyticAt (0,v))

end FPW.IncidentEndpoint
