import FPW.Realization

/-!
Quantifier order in the feedback argument. Eventual means an arithmetic tail
of integers. No obstacles indexed by infinity enter the conclusion.

The physical inputs are kept explicit. This theorem by itself does not
construct the two local scattering operators.
-/
noncomputable section
namespace FPW.WallProblem

open Filter Set Metric ModeBanach
open scoped Topology NNReal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {Y : ℕ → Type*} [∀ N, NormedAddCommGroup (Y N)] [∀ N, NormedSpace ℝ (Y N)]
  [∀ N, NormedSpace ℂ (Y N)]
  {w : WallProblem V} {c : ℝ} {H : ℕ → ℂ}
  {K : ℕ → (N : ℕ) → Y N →L[ℝ] V}
  {P : ℕ → (N : ℕ) → Space → V →L[ℝ] Y N}
  {F : ℕ → ℕ → V} {B C : ℕ → ℝ≥0} {C₀ : ℝ} {e : ℕ → ℕ → ℝ}

theorem physical_reduction
    (hw : w.LocalLaws) (ht : Transfer w.L w.b c H)
    (hΦ : AnalyticAt ℝ w.Φ (0,w.v₀)) (hbase : w.Φ (0,w.v₀) = 0)
    (hd : DirectionalFormula w.L w.b c H (weight w.s) w.Φ w.v₀)
    (he : ∀ᶠ M in atTop, Tendsto (e M) atTop (𝓝 0))
    (hb : ∀ᶠ M in atTop, ∀ᶠ N in atTop,
      ‖K M N‖ ≤ (B M : ℝ) ∧
      (∀ g ∈ closedBall (0 : Space) w.gRadius, ‖P M N g‖ ≤ (feedbackRate (C M) N : ℝ)) ∧
      LipschitzOnWith (feedbackRate (C M) N) (P M N) (closedBall (0 : Space) w.gRadius) ∧
      dist (F M N) w.v₀ ≤ C₀ / (M : ℝ) + e M N)
    (ha : ∀ᶠ M in atTop, ∀ᶠ N in atTop,
      Nonempty (w.ArrayLaws M N (K M N) (P M N) (F M N))) :
    AllParameterCounterexamples := by
  have hsize := (eventually_small_wall_bounds (X := Space) hw.ab (traceBound w.s)).and
    (closedBall_mem_nhds (0 : Space) hw.g_pos : ∀ᶠ g in 𝓝 (0 : Space), g ∈ closedBall 0 w.gRadius)
  obtain ⟨R,hR,hfit⟩ := nhds_basis_closedBall.eventually_iff.mp hsize
  have hsub : closedBall (0 : Space) R ⊆ closedBall 0 w.gRadius := fun _ hx => (hfit hx).2
  have hb' : ∀ᶠ M in atTop, ∀ᶠ N in atTop,
      ‖K M N‖ ≤ (B M : ℝ) ∧
      (∀ g ∈ closedBall (0 : Space) R, ‖P M N g‖ ≤ (feedbackRate (C M) N : ℝ)) ∧
      LipschitzOnWith (feedbackRate (C M) N) (P M N) (closedBall (0 : Space) R) ∧
      dist (F M N) w.v₀ ≤ C₀ / (M : ℝ) + e M N := by
    filter_upwards [hb] with M hM
    filter_upwards [hM] with N hN
    exact ⟨hN.1,fun g hg => hN.2.1 g (hsub hg),hN.2.2.1.mono hsub,hN.2.2.2⟩
  have hs := coupled_selection hΦ hbase (shape_hasFDerivAt ht (weight_pos w.s) hΦ hd)
    hR hw.v_pos he hb'
  obtain ⟨M,⟨hM,hphys⟩,hpos⟩ := ((hs.and ha).and (eventually_gt_atTop 0)).exists
  have hM' : (0 : ℝ) < M := by exact_mod_cast hpos
  obtain ⟨N,⟨hN,⟨a⟩⟩,hring⟩ :=
    ((hM.and hphys).and (eventually_ringGeometry hM' (2*w.A))).exists
  obtain ⟨g,v,hg,hv,_,heq,G,r,δ,l,hG,hv',rfl⟩ := hN
  obtain ⟨⟨hη,hgap⟩,hg'⟩ := hfit hg
  exact (hw.realize a hring hG hv hv' hg' hη hgap heq).all

end FPW.WallProblem
