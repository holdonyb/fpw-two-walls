import FPW.WallObservation
import FPW.IncomingTrace

/-!
# Directions of the actual solved central wall

Only the regular input radius and the Sobolev index remain as parameters.
The selected radii and the incident normalization are the ones used by
the physical Hankel transfer.
-/

noncomputable section
namespace FPW.WallObservation

open Set Filter Topology MeasureTheory AddCircle ModeBanach WallVariation
open scoped Real ENNReal

local instance : Fact (0 < (2 : ℝ) * π) := ⟨by positivity⟩

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 512

variable {D : ℝ} {s : ℕ}


/-- The density map is complex linear in a fixed incident field, with
real analytic dependence on the real shape parameter. -/
def density (D : ℝ) (hs : 4 ≤ s) (g : Space) : Input →L[ℂ] LogCircleL2 :=
  (WallSolve.response gap_pos.le hs g).comp (IncidentRead.incoming D a gap_pos.le hs g)

theorem density_analytic (hD : a < D) (hs : 4 ≤ s) : AnalyticAt ℝ (density D hs) 0 :=
  composeDensity_analytic (S := WallSolve.response gap_pos.le hs)
    (Q := IncidentRead.incoming D a gap_pos.le hs) (WallSolve.response_analytic gap_pos.le hs)
    (IncidentRead.incoming_analytic a_pos hD gap_pos.le hs)

theorem density_eq_solve (D : ℝ) (hs : 4 ≤ s) (g : Space) (v : Input) :
    density D hs g v =
      WallSolve.solve gap_pos.le hs (input (IncidentRead.incoming D a gap_pos.le hs)) g v := rfl

theorem density_zero (hD : a < D) (hs : 4 ≤ s) :
    density D hs 0 (RegularInput.base D) = 0 :=
  composeDensity_zero (Q := IncidentRead.incoming D a gap_pos.le hs) hD hs (WallSolve.response gap_pos.le hs)
    (IncidentRead.incoming_ae a_pos hD gap_pos.le hs)

theorem solution_density (D : ℝ) (hs : 4 ≤ s) (g : Space) (v : Input) :
    solution hs (IncidentRead.incoming D a gap_pos.le hs) g v =
      centerTwoLayers (IncidentWallBasis.y a gap_pos.le hs g) (diskSource 0 (a/2))
        (WallDiagonal.outer (density D hs g v)) (WallDiagonal.inner (density D hs g v)) := rfl

theorem solution_layer (D : ℝ) (hs : 4 ≤ s) (g : Space) (v : Input) :
    solution hs (IncidentRead.incoming D a gap_pos.le hs) g v =
      WallSolve.layer gap s g (density D hs g v) :=
  solution_eq_layer hs (IncidentRead.incoming D a gap_pos.le hs) g v

theorem solution_zero (hD : b < D) (hs : 4 ≤ s) :
    solution hs (IncidentRead.incoming D a gap_pos.le hs) 0 (RegularInput.base D) = 0 :=
  solution_at_base (Q := IncidentRead.incoming D a gap_pos.le hs) hD hs (IncidentRead.incoming_ae a_pos (a_lt_b.trans hD) gap_pos.le hs)


theorem actual_variations (hD : b < D) (hs : 4 ≤ s) :
    Variations s (modes s (RegularInput.evaluate D)
      (solution hs (IncidentRead.incoming D a gap_pos.le hs))) (RegularInput.base D) :=
  solution_variations (Q := IncidentRead.incoming D a gap_pos.le hs) hD hs
    (IncidentRead.incoming_analytic a_pos (a_lt_b.trans hD) gap_pos.le hs)
    (IncidentRead.incoming_ae a_pos (a_lt_b.trans hD) gap_pos.le hs)

theorem directions (hD : b < D) (hs : 4 ≤ s) :
    WallSolution.PhysicalDirections gap b C d R s
      (modes s (RegularInput.evaluate D) (solution hs (IncidentRead.incoming D a gap_pos.le hs)))
      (RegularInput.base D) :=
  solution_directions (Q := IncidentRead.incoming D a gap_pos.le hs) hD hs
    (IncidentRead.incoming_analytic a_pos (a_lt_b.trans hD) gap_pos.le hs)
    (IncidentRead.incoming_ae a_pos (a_lt_b.trans hD) gap_pos.le hs)


/-- Joint analytic dependence for physical evaluations and the endpoint map. -/
theorem density_pair_analytic (hD : a < D) (hs : 4 ≤ s) (v : Input) :
    AnalyticAt ℝ (fun p : Space × Input => density D hs p.1 p.2) (0, v) := by
  let T : (Input →L[ℂ] LogCircleL2) →L[ℝ] Input →L[ℝ] LogCircleL2 :=
    ContinuousLinearMap.restrictScalarsL ℂ Input LogCircleL2 ℝ ℝ
  have h := (ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := Input →L[ℂ] LogCircleL2)
    (F := Input →L[ℝ] LogCircleL2) T (density D hs 0)).comp (density_analytic hD hs)
  have hd := h.comp (x := ((0 : Space), v)) (f := Prod.fst)
    ((ContinuousLinearMap.fst ℝ Space Input).analyticAt _)
  have hv := (ContinuousLinearMap.snd ℝ Space Input).analyticAt ((0 : Space), v)
  have hA := ContinuousLinearMap.analyticAt_bilinear (𝕜 := ℝ)
    (E := Input →L[ℝ] LogCircleL2) (F := Input) (G := LogCircleL2)
    (ContinuousLinearMap.id ℝ _) (T (density D hs 0), v)
  exact hA.comp (f := fun p : Space × Input => (T (density D hs p.1), p.2))
    (x := ((0 : Space), v)) (hd.prod hv)

theorem real_input_analytic (hD : a < D) (hs : 4 ≤ s) :
    AnalyticAt ℝ (input (IncidentRead.incoming D a gap_pos.le hs)) 0 :=
  input_analytic (IncidentRead.incoming_analytic a_pos hD gap_pos.le hs)

theorem outer_density_analytic (hD : a < D) (hs : 4 ≤ s) :
    AnalyticAt ℝ (fun g => WallDiagonal.outer.comp (density D hs g)) 0 := by
  let T : (Input →L[ℂ] LogCircleL2) →L[ℝ] (Input →L[ℂ] LogCircleL2) :=
    ((ContinuousLinearMap.compL ℂ Input LogCircleL2 LogCircleL2) WallDiagonal.outer).restrictScalars ℝ
  have h : AnalyticAt ℝ T (density D hs 0) :=
    ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := Input →L[ℂ] LogCircleL2)
      (F := Input →L[ℂ] LogCircleL2) T _
  exact h.comp (f := density D hs) (x := (0 : Space)) (density_analytic hD hs)

theorem inner_density_analytic (hD : a < D) (hs : 4 ≤ s) :
    AnalyticAt ℝ (fun g => WallDiagonal.inner.comp (density D hs g)) 0 := by
  let T : (Input →L[ℂ] LogCircleL2) →L[ℝ] (Input →L[ℂ] LogCircleL2) :=
    ((ContinuousLinearMap.compL ℂ Input LogCircleL2 LogCircleL2) WallDiagonal.inner).restrictScalars ℝ
  have h : AnalyticAt ℝ T (density D hs 0) :=
    ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := Input →L[ℂ] LogCircleL2)
      (F := Input →L[ℂ] LogCircleL2) T _
  exact h.comp (f := density D hs) (x := (0 : Space)) (density_analytic hD hs)


end FPW.WallObservation

