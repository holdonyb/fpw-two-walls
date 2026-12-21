import FPW.FocusBackground
import FPW.HankelArrayTrace

/-!
# Pointwise cancellation on the actual finite array

The trace is identified first on each individual circle by continuity
and Haar-a.e. equality. A boundary point of a finite union lies on at
least one circle. This last assertion does not require disjointness.
-/

noncomputable section
namespace FPW

open HankelArray MeasureTheory Filter

variable {M B : ℝ} {N : ℕ} {f : Field}

theorem microArray_frontier_disk {x : ℂ} (hx : x ∈ frontier (microArray M N)) :
    ∃ i : Fin N, x ∈ frontier (Metric.ball (ringCenter i) (microRadius M i)) := by
  have hcl := frontier_subset_closure hx
  rw [microArray, closure_iUnion_of_finite] at hcl
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hcl
  exact ⟨i, hi, fun h => hx.2 (interior_mono (Set.subset_iUnion
    (fun j : Fin N => Metric.ball (ringCenter j) (microRadius M j)) i) h)⟩

theorem focusArrayResponse_wall_disk (h : Ready M N) (s : SampleBound M N f B) (i : Fin N) :
    ∀ x ∈ frontier (Metric.ball (ringCenter i) (microRadius M i)),
      f x + focusArrayResponse M N s.tr x = 0 := by
  have hl : LipschitzOnWith ⟨B, s.nonneg⟩ f (microClosedDisk M i) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [dist_eq_norm, dist_eq_norm]
    exact s.lip i x hx y hy
  have hs : frontier (Metric.ball (ringCenter i) (microRadius M i)) ⊆
      microClosedDisk M i := by
    unfold microClosedDisk
    rw [← closure_ball _ (microRadius_pos M i).ne']
    exact frontier_subset_closure
  exact disk_wall_of_ae (ringCenter i) (microRadius_pos M i)
    ((hl.continuousOn.mono hs).add (focusArrayResponse_continuous M s.tr).continuousOn)
    (sample_field_zero_ae h s i)

theorem focusArrayResponse_wall (h : Ready M N) (s : SampleBound M N f B) :
    ∀ x ∈ frontier (microArray M N), f x + focusArrayResponse M N s.tr x = 0 := by
  intro x hx
  obtain ⟨i, hi⟩ := microArray_frontier_disk hx
  exact focusArrayResponse_wall_disk h s i x hi

/-- A field-valued representative of the incident trace on the array.
Only the restriction to the actual array wall is prescribed. -/
def focusArrayBoundary (M : ℝ) (N : ℕ) : Traces N →ₗ[ℂ] Field :=
  -focusArrayMap M N

theorem focusArrayMap_trace (M : ℝ) (y : Traces N) :
    ∀ x ∈ frontier (microArray M N), focusArrayMap M N y x = -focusArrayBoundary M N y x := by
  intro x _
  exact (neg_neg _).symm

theorem focusArrayBoundary_sample (h : Ready M N) (s : SampleBound M N f B) :
    Set.EqOn (focusArrayBoundary M N s.tr) f (frontier (microArray M N)) := by
  intro x hx
  exact (eq_neg_of_add_eq_zero_left (focusArrayResponse_wall h s x hx)).symm

theorem focusArrayBoundary_plane (h : Ready M N) :
    Set.EqOn (focusArrayBoundary M N (planeSampleBound h.pos N).tr)
      (planeWave 1 1) (frontier (microArray M N)) :=
  focusArrayBoundary_sample h (planeSampleBound h.pos N)

/-- The bare finite ring itself satisfies the obstacle contract. -/
theorem RingGeometry.microArray_admissible (h : RingGeometry M B N) :
    Admissible (microArray M N) := by
  refine ⟨?_, N, fun j => Metric.ball (ringCenter j) (microRadius M j), rfl,
    fun j => jordan_ball _ (h.radius_pos j), ?_⟩
  · have he : IsConnected (exterior (∅ : Set ℂ)) := by
      simpa only [exterior, closure_empty, Set.compl_empty] using
        (isConnected_univ : IsConnected (Set.univ : Set ℂ))
    simpa only [Set.empty_union, microArray] using h.exterior_connected he (by simp)
  · intro i j hij
    rw [closure_ball _ (h.radius_pos i).ne', closure_ball _ (h.radius_pos j).ne']
    exact h.pairwise_disjoint hij

theorem focusArrayResponse_solution (h : Ready M N) :
    Solution 1 1 (microArray M N)
      (focusArrayResponse M N (planeSampleBound h.pos N).tr)
      (focusDensityFar M (response M N (planeSampleBound h.pos N).tr)) :=
  (focusArrayResponse_radiator M (planeSampleBound h.pos N).tr).solution
    (norm_one : ‖(1 : ℂ)‖ = 1) (focusArrayResponse_wall h (planeSampleBound h.pos N))

/-- For every fixed observation ball the total field of one actual
unit-amplitude plane wave, divided by the nonzero gain, approximates the
first angular Bessel mode. Both parameters remain finite. -/
theorem eventually_focus_physical {A ε : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      Admissible (microArray M N) ∧
      Metric.closedBall (0 : ℂ) A ⊆ exterior (microArray M N) ∧
      focusLambda M N ≠ 0 ∧
      ∃ s F : Field, Solution 1 1 (microArray M N) s F ∧
        ∀ X ∈ Metric.closedBall (0 : ℂ) A,
          ‖(focusLambda M N)⁻¹ • total 1 1 s X - besselV0 X‖ < ε := by
  filter_upwards [eventually_gt_atTop 0, eventually_focusArrayFree_lt_nat A hε]
    with M hm hfree
  have hM : (0 : ℝ) < M := by exact_mod_cast hm
  filter_upwards [eventually_ready hM, eventually_ringGeometry hM A,
    eventually_focusSeparation hM A, hfree hM] with N h hg hs hf
  refine ⟨hg.microArray_admissible, hs.closedBall_subset hA, focusLambda_ne_zero hM N,
    _, _, focusArrayResponse_solution h, ?_⟩
  intro X hx
  exact hf X (by simpa only [Metric.mem_closedBall, dist_zero_right] using hx)

theorem exists_focus_physical {A ε : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) :
    ∃ (D : Set ℂ) (s F : Field) (z : ℂ), Admissible D ∧
      Metric.closedBall (0 : ℂ) A ⊆ exterior D ∧ z ≠ 0 ∧ Solution 1 1 D s F ∧
      ∀ X ∈ Metric.closedBall (0 : ℂ) A, ‖z⁻¹ • total 1 1 s X - besselV0 X‖ < ε := by
  obtain ⟨M, hM⟩ := (eventually_focus_physical hA hε).exists
  obtain ⟨N, hD, hout, hz, s, F, hsol, h⟩ := hM.exists
  exact ⟨microArray M N, s, F, focusLambda M N, hD, hout, hz, hsol, h⟩

end FPW
