import FPW.ArrayCoupling
import FPW.CenterArray

/-!
# Exact feedback for center fields represented by two actual layers

The source radius and the density Lipschitz constants are fixed before either integer
parameter is chosen. Only the neighborhood of admissible center shapes is reduced.
-/

noncomputable section
namespace FPW.RegularInput

open Set Filter Metric HankelArray ModeBanach
open scoped Topology Real NNReal

variable {w : WallProblem V}
  {L : ℝ} {y : Space → LogTheta → ℂ} {b : LogTheta → ℂ}
  {T U : Space → V →L[ℝ] LogCircleL2}

def TwoLayerField (w : WallProblem V) (y : Space → LogTheta → ℂ) (b : LogTheta → ℂ)
    (T U : Space → V →L[ℝ] LogCircleL2) : Prop :=
  ∀ g ∈ closedBall (0:Space) w.gRadius, ∀ v ∈ ball w.v₀ w.vRadius,
    EqOn (w.σ g v) (centerTwoLayers (y g) b (T g v) (U g v)) {x | 2 * w.A < ‖x‖}

theorem center_samples_eventually {A B W : ℝ≥0} (hL : 0 ≤ L)
    (hd : CenterReturnData (closedBall (0:Space) w.gRadius) L y b T U A B W)
    (hs : TwoLayerField w y b T U) :
    ∀ᶠ M : ℕ in atTop, ∀ᶠ N in atTop,
      Samples w M N (centerReturn M N L y b T U) ∧
      (∀ g ∈ closedBall (0:Space) w.gRadius, ‖centerReturn M N L y b T U g‖ ≤
        (feedbackRate (centerReturnConst A B W) N : ℝ)) ∧
      LipschitzOnWith (feedbackRate (centerReturnConst A B W) N) (centerReturn M N L y b T U)
        (closedBall (0:Space) w.gRadius) := by
  filter_upwards [eventually_gt_atTop (0:ℕ)] with M hm
  have hM : (0:ℝ) < M := by exact_mod_cast hm
  filter_upwards [eventually_ready hM, eventually_centerGap hM hL,
    ringRadius_tendsto_atTop.eventually (eventually_gt_atTop (4*w.A))]
    with N hr hg hR
  refine ⟨?_, centerReturn_bounds hg hd⟩
  intro g hgm v hv x hx
  have hx' : x ∈ {z | 2 * w.A < ‖z‖} := by
    obtain ⟨j,hj⟩ := microArray_frontier_disk hx
    have hcl := frontier_subset_closure hj
    rw [closure_ball _ (microRadius_pos _ j).ne'] at hcl
    change 2 * w.A < ‖x‖
    linarith only [hg.lower j hcl, hR, hL]
  exact (centerReturn_traceMap hr hg (hd.moving g hgm) hd.fixed T U v hx).trans
    (hs g hgm v hv hx').symm

def smallerShape (w : WallProblem V) (r : ℝ) : WallProblem V :=
  { w with gRadius := min w.gRadius r }

theorem smallerShape_laws (hw : w.LocalLaws) {r : ℝ} (hr : 0 < r) :
    (smallerShape w r).LocalLaws := by
  have hm : closedBall (0:Space) (min w.gRadius r) ⊆ closedBall (0:Space) w.gRadius :=
    closedBall_subset_closedBall (min_le_left _ _)
  refine ⟨hw.a_pos, hw.ab, hw.bA, hw.L_pos, hw.regularity, lt_min hw.g_pos hr, hw.v_pos,
    hw.rot_zero, ?_, ?_, ?_, ?_⟩
  · intro v hv
    filter_upwards [hw.covariance v hv] with α hα g hg hroot
    exact hα g (hm hg) hroot
  · exact fun g hg => hw.inner_trace g (hm hg)
  · exact fun g hg => hw.outer_trace g (hm hg)
  · exact fun g hg => hw.radiation g (hm hg)

theorem smallerShape_coordinates (hc : Coordinates w) (r : ℝ) : Coordinates (smallerShape w r) :=
  ⟨hc.incident, hc.base_input, hc.orbit⟩

theorem with_center_data {c : ℝ} {H : ℕ → ℂ}
    (hw : w.LocalLaws) (hc : Coordinates w) (ht : Transfer w.L w.b c H)
    (hΦ : AnalyticAt ℝ w.Φ (0,w.v₀)) (hbase : w.Φ (0,w.v₀) = 0)
    (hd : DirectionalFormula w.L w.b c H (weight w.s) w.Φ w.v₀)
    (hs : TwoLayerField w y b T U) (hL : 0 ≤ L)
    {r : ℝ} (hr : 0 < r) {A B W : ℝ≥0}
    (hdata : CenterReturnData (closedBall (0:Space) r) L y b T U A B W) :
    AllParameterCounterexamples := by
  let w' := smallerShape w r
  have h₁ : closedBall (0:Space) w'.gRadius ⊆ closedBall (0:Space) w.gRadius :=
    closedBall_subset_closedBall (min_le_left _ _)
  have h₂ : closedBall (0:Space) w'.gRadius ⊆ closedBall (0:Space) r :=
    closedBall_subset_closedBall (min_le_right _ _)
  have hd' : CenterReturnData (closedBall (0:Space) w'.gRadius) L y b T U A B W :=
    ⟨fun g hg => hdata.moving g (h₂ hg), hdata.fixed,
      fun g hg g' hg' => hdata.displacement g (h₂ hg) g' (h₂ hg'),
      fun g hg => hdata.first g (h₂ hg), fun g hg => hdata.second g (h₂ hg),
      hdata.first_lip.mono h₂, hdata.second_lip.mono h₂⟩
  have hs' : TwoLayerField w' y b T U := fun g hg => hs g (h₁ hg)
  exact with_array (w := w') (P := fun M : ℕ => fun N => centerReturn M N L y b T U)
    (C := fun _ => centerReturnConst A B W) (smallerShape_laws hw hr)
    (smallerShape_coordinates hc r) ht hΦ hbase hd (center_samples_eventually hL hd' hs')

theorem with_center_layers {c : ℝ} {H : ℕ → ℂ}
    (hw : w.LocalLaws) (hc : Coordinates w) (ht : Transfer w.L w.b c H)
    (hΦ : AnalyticAt ℝ w.Φ (0,w.v₀)) (hbase : w.Φ (0,w.v₀) = 0)
    (hd : DirectionalFormula w.L w.b c H (weight w.s) w.Φ w.v₀)
    (hs : 4 ≤ w.s) (hT : AnalyticAt ℝ T 0) (hU : AnalyticAt ℝ U 0)
    (hfield : TwoLayerField w (IncidentWallBasis.y w.a hw.L_pos.le hs)
      (diskSource 0 (w.a/2)) T U) :
    AllParameterCounterexamples := by
  obtain ⟨r, hr, _, _, _, hdata⟩ :=
    centerReturnData_of_analytic hw.a_pos hw.L_pos.le hs hT hU
  exact with_center_data hw hc ht hΦ hbase hd hfield (by linarith [hw.a_pos]) hr hdata

end FPW.RegularInput
