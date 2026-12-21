import FPW.FeedbackAssembly
import FPW.ImplicitWall

/-!
The implicit function theorem gives an open ball in V. The scattering
estimates are valid on a prescribed small ball in X. This module handles
the two restrictions in this order and obtains a common *finite* choice.
-/
noncomputable section
namespace FPW
open Metric Filter
open scoped NNReal Topology

variable {X V U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup U] [NormedSpace ℝ U]
  [CompleteSpace X] [CompleteSpace V]
  {Y : ℕ → Type*} [∀ N, NormedAddCommGroup (Y N)] [∀ N, NormedSpace ℝ (Y N)]
  {K : ℕ → (N : ℕ) → Y N →L[ℝ] V}
  {P : ℕ → (N : ℕ) → X → V →L[ℝ] Y N}
  {F : ℕ → ℕ → V} {B C : ℕ → ℝ≥0} {C₀ : ℝ} {e : ℕ → ℕ → ℝ}
  {v₀ : V} {R δ : ℝ} {L : ℝ≥0}
  {Φ : X × V → U} {A : X ≃L[ℝ] U}

theorem coupled_selection
    (hF : AnalyticAt ℝ Φ (0,v₀)) (hbase : Φ (0,v₀) = 0)
    (hshape : HasFDerivAt (fun x => Φ (x,v₀)) A.toContinuousLinearMap 0)
    (hR : 0 < R) (hδ : 0 < δ)
    (he : ∀ᶠ M in atTop, Tendsto (e M) atTop (𝓝 0))
    (hb : ∀ᶠ M in atTop, ∀ᶠ N in atTop,
      ‖K M N‖ ≤ (B M : ℝ) ∧
      (∀ g ∈ closedBall (0 : X) R, ‖P M N g‖ ≤ (feedbackRate (C M) N : ℝ)) ∧
      LipschitzOnWith (feedbackRate (C M) N) (P M N) (closedBall (0 : X) R) ∧
      dist (F M N) v₀ ≤ C₀ / (M : ℝ) + e M N) :
    ∀ᶠ M in atTop, ∀ᶠ N in atTop,
      ∃ (g : X) (v : V), g ∈ closedBall 0 R ∧ v ∈ ball v₀ δ ∧ Φ (g,v) = 0 ∧
        v = F M N + K M N (P M N g v) ∧
        ∃ (G : V → X) (r₀ δ₀ : ℝ) (L : ℝ≥0), IsImplicitWall Φ v₀ G r₀ δ₀ L ∧
          v ∈ ball v₀ δ₀ ∧ g = G v := by
  obtain ⟨G,r₀,δ₀,L,hG⟩ := implicitWall_exists hF hbase hshape
  let r := min (min (δ₀ / 2) (δ / 2)) (R / ((L:ℝ) + 1))
  have h₀ := hG.input_pos
  have hr : 0 < r := by unfold r; positivity
  have hr₁ : r < δ₀ :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self h₀)
  have hr₂ : r < δ :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ)
  have hr₃ : r ≤ R / ((L:ℝ) + 1) := min_le_right _ _
  have hsmall : dist (G v₀) 0 + (L:ℝ)*r ≤ R := by
    rw [hG.at_base, dist_self, zero_add, mul_comm]
    linarith only [hr, (le_div_iff₀ (by positivity : 0 < (L:ℝ)+1)).mp hr₃]
  have incl : closedBall v₀ r ⊆ ball v₀ δ₀ := closedBall_subset_ball hr₁
  have hl := hG.lipschitz.mono incl
  have sol := feedbackAssembly_eventually hr hl hsmall he hb
  filter_upwards [sol] with M hM
  filter_upwards [hM] with N hN
  obtain ⟨v,⟨hv,hv'⟩,_⟩ := hN
  refine ⟨G v, v, ?_, closedBall_subset_ball hr₂ hv, hG.projected_zero _ (incl hv),
    hv', G,r₀,δ₀,L,hG,incl hv,rfl⟩
  have hi := hl.dist_le_mul v hv v₀ (mem_closedBall_self hr.le)
  rw [hG.at_base] at hi hsmall
  rw [dist_self, zero_add] at hsmall
  exact mem_closedBall.mpr (hi.trans ((mul_le_mul_of_nonneg_left
    (mem_closedBall.mp hv) L.coe_nonneg).trans hsmall))

end FPW
