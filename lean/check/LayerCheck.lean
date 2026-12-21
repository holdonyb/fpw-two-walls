import FPW

/-! Inspect the sign, the two-sided inverse and its physical angular trace. -/
noncomputable section
namespace FPW.WallSolve
open CircleSelf MeasureTheory AddCircle Set Filter WallDivide WallLayerShape
open scoped Real Topology ENNReal NNReal
local instance : Fact (0 < (2 : ℝ) * π) := ⟨by positivity⟩

/-- The response cancels incident values. The actual inverse is its negative. -/
theorem audit_inverse {L : ℝ} {s : ℕ} (hL : 0 ≤ L) (hs : 4 ≤ s) :
    ∃ inv : Shape → Response,
      AnalyticAt ℝ inv 0 ∧ AnalyticAt ℝ (A hL hs) 0 ∧
      ∀ᶠ u in 𝓝 (0 : Shape),
        (∀ q : Trace, A hL hs u (inv u q) = q) ∧
        (∀ f : LogCircleL2, inv u (A hL hs u f) = f) ∧
        (∀ q : Trace, trace q =ᵐ[logCircleMeasure]
          (fun t => layer L s u (inv u q) (wall L s u t))) := by
  refine ⟨fun u => -response hL hs u, (response_analytic hL hs).neg,
    A_analytic hL hs, ?_⟩
  filter_upwards [A_response hL hs, A_injective hL hs, A_ae hL hs] with u hu hi ha
  have hr (q : Trace) : A hL hs u ((-response hL hs u) q) = q := by
    change A hL hs u (-(response hL hs u q)) = q
    rw [map_neg, hu q, neg_neg]
  refine ⟨hr, fun f => hi (hr _), ?_⟩
  intro q
  have h := ha ((-response hL hs u) q)
  rw [hr q] at h
  exact h

#print axioms audit_inverse
#print axioms A_ae
#print axioms layer_eq
#check audit_inverse
end FPW.WallSolve
end
