import FPW.CenterReturn
import FPW.ArrayInput
import FPW.IncidentWallBasis

/-!
# From analytic layer densities to the physical array input

The change of normalization is handled by linearity of the physical trace map. The
density estimates use only analyticity at the circular reference shape. The actual
inner-wall parametrisation comes from the strip evaluation.
-/

noncomputable section
namespace FPW
open HankelArray CircleSelf MeasureTheory Set Filter
open scoped Real NNReal Topology

local instance : Fact (0 < (2 : ℝ) * π) := ⟨by positivity⟩

variable {E V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {M L : ℝ} {N : ℕ} {b : LogTheta → ℂ}
  {y : E → LogTheta → ℂ} {T U : E → V →L[ℝ] LogCircleL2} {g : E}

/-- Sampling and the physical array boundary have inverse normalizations. The result
holds pointwise on the entire frontier of the finite union. -/
theorem centerReturn_traceMap (hr : Ready M N) (h : CenterGap M N L)
    (hy : CenterSource (y g) L) (hb : CenterSource b L)
    (T U : E → V →L[ℝ] LogCircleL2) (v : V) :
    EqOn (RegularInput.Usable.traceMap M N (centerReturn M N L y b T U g v))
      (centerTwoLayers (y g) b (T g v) (U g v)) (frontier (microArray M N)) := by
  rw [RegularInput.Usable.traceMap, LinearMap.smul_apply, ← map_smul,
    centerReturn_mul h hy hb T U v, map_add]
  intro x hx
  exact congrArg₂ (· + ·) (focusArrayBoundary_sample hr (h.l2_sample hy (T g v)) hx)
    (focusArrayBoundary_sample hr (h.l2_sample hb (U g v)) hx)

section AnalyticBounds
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem densityLocal {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : AnalyticAt ℝ f 0) :
    ∃ K W : ℝ≥0, ∃ S ∈ 𝓝 (0:E), LipschitzOnWith K f S ∧ ∀ z ∈ S, ‖f z‖ ≤ (W:ℝ) := by
  obtain ⟨K, S, hS, hk⟩ := hf.hasStrictFDerivAt.exists_lipschitzOnWith
  let W : ℝ≥0 := ⟨‖f 0‖ + 1, by positivity⟩
  have hw : ∀ᶠ z in 𝓝 (0:E), ‖f z‖ < (W:ℝ) :=
    hf.continuousAt.norm.eventually_lt_const (by change ‖f 0‖ < ‖f 0‖ + 1; linarith)
  exact ⟨K, W, S ∩ {z | ‖f z‖ < (W:ℝ)}, inter_mem hS hw, hk.mono inter_subset_left,
    fun _ hz => (show _ < _ from hz.2).le⟩

theorem centerReturnData_local {A : ℝ≥0}
    (hy : ∀ᶠ g in 𝓝 (0:E), CenterSource (y g) L) (hb : CenterSource b L)
    (hm : ∀ g g' : E, ∀ᵐ t ∂logCircleMeasure,
      ‖y g t - y g' t‖ ≤ (A:ℝ) * dist g g')
    (hT : AnalyticAt ℝ T 0) (hU : AnalyticAt ℝ U 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ B W : ℝ≥0, CenterReturnData (Metric.closedBall (0:E) r)
      L y b T U A B W := by
  obtain ⟨B₁, W₁, S₁, hs₁, ht, hn₁⟩ := densityLocal hT
  obtain ⟨B₂, W₂, S₂, hs₂, hu, hn₂⟩ := densityLocal hU
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (show {g | CenterSource (y g) L} ∈ 𝓝 (0:E) from hy) (inter_mem hs₁ hs₂))
  refine ⟨r, hr, max B₁ B₂, max W₁ W₂, fun g hg => (hsub hg).1, hb,
    fun g _ g' _ => hm g g', ?_, ?_, ?_, ?_⟩
  · exact fun g hg => (hn₁ g (hsub hg).2.1).trans (by exact_mod_cast le_max_left W₁ W₂)
  · exact fun g hg => (hn₂ g (hsub hg).2.2).trans (by exact_mod_cast le_max_right W₁ W₂)
  · exact (ht.mono fun _ hg => (hsub hg).2.1).weaken (le_max_left _ _)
  · exact (hu.mono fun _ hg => (hsub hg).2.2).weaken (le_max_right _ _)

end AnalyticBounds

section MovingWall
open ModeBanach
variable {a : ℝ} {s : ℕ} {T₁ U₁ : Space → V →L[ℝ] LogCircleL2}

theorem centerMoving_displacement (ha : 0 < a) (hL : 0 ≤ L) (hs : 4 ≤ s)
    (u v : Space) (t : LogTheta) :
    ‖IncidentWallBasis.y a hL hs u t - IncidentWallBasis.y a hL hs v t‖ ≤
      a * traceBound s * dist u v := by
  induction t using QuotientAddGroup.induction_on with
  | _ θ =>
    rw [IncidentWallBasis.y_real, IncidentWallBasis.y_real, IncidentWallBasis.X_inner a hL hs,
      IncidentWallBasis.X_inner a hL hs, recoveredWall, recoveredWall, ← mul_sub, add_sub_add_left_eq_sub,
      ← map_sub, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le, wallPhase,
      Complex.norm_exp_ofReal_mul_I, mul_one, dist_eq_norm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ev_bound (by constructor <;> linarith : 0 ∈ Icc 0 (2*L))
      (by omega : 3 ≤ s) θ (u-v)) ha.le

theorem centerMoving_eventually (ha : 0 < a) (hL : 0 ≤ L) (hs : 4 ≤ s) :
    ∀ᶠ u in 𝓝 (0 : Space), CenterSource (IncidentWallBasis.y a hL hs u) (2*a) := by
  have hh : ∀ᶠ u in 𝓝 (0 : Space), a * traceBound s * dist u (0 : Space) < a := by
    have hc : Continuous (fun u : Space => a * traceBound s * dist u 0) := by fun_prop
    exact hc.continuousAt.eventually_lt_const (by simpa using ha)
  filter_upwards [hh] with u hu
  refine ⟨(IncidentWallBasis.y_continuous _ _ _ _).measurable, fun t => ?_⟩
  have hz : ‖IncidentWallBasis.y a hL hs 0 t‖ = a := by
    induction t using QuotientAddGroup.induction_on with
    | _ θ =>
      rw [IncidentWallBasis.y_real, IncidentWallBasis.X_inner a hL hs, recoveredWall, map_zero,
        add_zero, mul_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le,
        wallPhase, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hm := (norm_sub_norm_le _ _).trans (centerMoving_displacement ha hL hs u 0 t)
  linarith only [hm, hz, hu]

theorem centerReturnData_of_analytic (ha : 0 < a) (hL : 0 ≤ L) (hs : 4 ≤ s)
    (hT : AnalyticAt ℝ T₁ 0) (hU : AnalyticAt ℝ U₁ 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ A B W : ℝ≥0, CenterReturnData (Metric.closedBall (0:Space) r)
      (2*a) (IncidentWallBasis.y a hL hs) (diskSource 0 (a/2)) T₁ U₁ A B W := by
  let A : ℝ≥0 := ⟨a * traceBound s, mul_nonneg ha.le (traceBound_pos s).le⟩
  obtain ⟨r, hr, B, W, hd⟩ := centerReturnData_local (A := A) (centerMoving_eventually ha hL hs)
    (centerAuxSource ha (by linarith))
    (fun u v => Eventually.of_forall (centerMoving_displacement ha hL hs u v)) hT hU
  exact ⟨r, hr, A, B, W, hd⟩

end MovingWall

end FPW
