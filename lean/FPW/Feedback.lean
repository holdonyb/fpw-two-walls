import FPW.Prelude

/-!
# PI525 §3. Exact feedback on the incident-field ball

The return operator is real-linear in the incident field and Lipschitz in the
shape. We solve the equation directly in the incident field. Only this space
needs to be complete. Both ball inclusions follow from numerical estimates.
-/

open Metric Filter
open scoped NNReal Topology

namespace FPW

variable {E V : Type*} [NormedAddCommGroup E] [NormedAddCommGroup V]
variable {G : V → E} {v₀ f : V} {r R : ℝ} {K τ : ℝ≥0}

/-- Control the shape even when the reference shape is not zero. -/
theorem feedback_shape_mem (hr : 0 < r)
    (hG : LipschitzOnWith K G (closedBall v₀ r))
    (hR : dist (G v₀) 0 + (K : ℝ) * r ≤ R)
    {x : V} (hx : x ∈ closedBall v₀ r) :
    G x ∈ closedBall (0 : E) R := by
  apply mem_closedBall.mpr
  calc
    dist (G x) 0 ≤ dist (G x) (G v₀) + dist (G v₀) 0 := dist_triangle _ _ _
    _ ≤ (K : ℝ) * r + dist (G v₀) 0 := by
      apply add_le_add_left
      exact (hG.dist_le_mul x hx v₀ (mem_closedBall_self hr.le)).trans
        (mul_le_mul_of_nonneg_left (mem_closedBall.mp hx) K.coe_nonneg)
    _ ≤ R := by rw [add_comm]; exact hR

private theorem feedback_norm_le {x : V} (hx : x ∈ closedBall v₀ r) :
    ‖x‖ ≤ ‖v₀‖ + r := by
  have hd := mem_closedBall.mp hx
  rw [dist_eq_norm] at hd
  calc
    ‖x‖ ≤ ‖x - v₀‖ + ‖v₀‖ := norm_le_norm_sub_add _ _
    _ ≤ r + ‖v₀‖ := add_le_add hd le_rfl
    _ = ‖v₀‖ + r := add_comm _ _

variable [NormedSpace ℝ V] {T : E → V →L[ℝ] V}

/-- The return term has norm at most τ times the largest incident norm. -/
theorem feedback_dist_le (hr : 0 < r)
    (hG : LipschitzOnWith K G (closedBall v₀ r))
    (hR : dist (G v₀) 0 + (K : ℝ) * r ≤ R)
    (hT : ∀ g ∈ closedBall (0 : E) R, ‖T g‖ ≤ (τ : ℝ))
    {x : V} (hx : x ∈ closedBall v₀ r) :
    dist (f + T (G x) x) v₀ ≤ dist f v₀ + (τ : ℝ) * (‖v₀‖ + r) := by
  calc
    dist (f + T (G x) x) v₀ ≤ dist (f + T (G x) x) f + dist f v₀ :=
      dist_triangle _ _ _
    _ = dist f v₀ + ‖T (G x) x‖ := by
      rw [add_comm f, dist_add_self_left, add_comm]
    _ ≤ dist f v₀ + (τ : ℝ) * (‖v₀‖ + r) :=
      add_le_add le_rfl <| ((T (G x)).le_opNorm x).trans <|
        mul_le_mul (hT _ (feedback_shape_mem hr hG hR hx)) (feedback_norm_le hx)
          (norm_nonneg _) τ.coe_nonneg

/-- Strict inclusion is a consequence of the free-field error and return bound. -/
theorem feedback_mapsTo_ball (hr : 0 < r)
    (hG : LipschitzOnWith K G (closedBall v₀ r))
    (hR : dist (G v₀) 0 + (K : ℝ) * r ≤ R)
    (hT : ∀ g ∈ closedBall (0 : E) R, ‖T g‖ ≤ (τ : ℝ))
    (hsmall : dist f v₀ + (τ : ℝ) * (‖v₀‖ + r) < r) :
    Set.MapsTo (fun x ↦ f + T (G x) x) (closedBall v₀ r) (ball v₀ r) :=
  fun _ hx ↦ mem_ball.mpr ((feedback_dist_le hr hG hR hT hx).trans_lt hsmall)

/-- Split the variation into motion of the input and motion of the operator. -/
theorem feedback_lipschitz_bound (hr : 0 < r)
    (hG : LipschitzOnWith K G (closedBall v₀ r))
    (hR : dist (G v₀) 0 + (K : ℝ) * r ≤ R)
    (hT : ∀ g ∈ closedBall (0 : E) R, ‖T g‖ ≤ (τ : ℝ))
    (hL : LipschitzOnWith τ T (closedBall (0 : E) R))
    {x y : V} (hx : x ∈ closedBall v₀ r) (hy : y ∈ closedBall v₀ r) :
    dist (f + T (G x) x) (f + T (G y) y) ≤
      ((τ : ℝ) + (τ : ℝ) * (K : ℝ) * (‖v₀‖ + r)) * dist x y := by
  have hxG := feedback_shape_mem hr hG hR hx
  have hyG := feedback_shape_mem hr hG hR hy
  have hdiff : ‖T (G x) - T (G y)‖ ≤ (τ : ℝ) * ((K : ℝ) * dist x y) := by
    rw [← dist_eq_norm]
    exact (hL.dist_le_mul _ hxG _ hyG).trans
      (mul_le_mul_of_nonneg_left (hG.dist_le_mul x hx y hy) τ.coe_nonneg)
  have hinput : dist (T (G x) x) (T (G x) y) ≤ (τ : ℝ) * dist x y := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact ((T (G x)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hT _ hxG) (norm_nonneg _))
  have hshape : dist (T (G x) y) (T (G y) y) ≤
      (τ : ℝ) * ((K : ℝ) * dist x y) * (‖v₀‖ + r) := by
    rw [dist_eq_norm, ← sub_apply]
    exact ((T (G x) - T (G y)).le_opNorm y).trans
      (mul_le_mul hdiff (feedback_norm_le hy) (norm_nonneg _) (by positivity))
  rw [dist_add_left]
  calc
    dist (T (G x) x) (T (G y) y) ≤
        dist (T (G x) x) (T (G x) y) + dist (T (G x) y) (T (G y) y) :=
      dist_triangle _ _ _
    _ ≤ (τ : ℝ) * dist x y + (τ : ℝ) * ((K : ℝ) * dist x y) * (‖v₀‖ + r) :=
      add_le_add hinput hshape
    _ = ((τ : ℝ) + (τ : ℝ) * (K : ℝ) * (‖v₀‖ + r)) * dist x y := by ring

variable [CompleteSpace V]

/-- Exact feedback. Uniqueness is local to the ball of admissible incidents. -/
theorem feedback_existsUnique (hr : 0 < r)
    (hG : LipschitzOnWith K G (closedBall v₀ r))
    (hR : dist (G v₀) 0 + (K : ℝ) * r ≤ R)
    (hT : ∀ g ∈ closedBall (0 : E) R, ‖T g‖ ≤ (τ : ℝ))
    (hL : LipschitzOnWith τ T (closedBall (0 : E) R))
    (hsmall : dist f v₀ + (τ : ℝ) * (‖v₀‖ + r) < r)
    (hcontract : (τ : ℝ) + (τ : ℝ) * (K : ℝ) * (‖v₀‖ + r) < 1) :
    ∃! v : V, v ∈ closedBall v₀ r ∧ v = f + T (G v) v := by
  let F : V → V := fun x ↦ f + T (G x) x
  let B := closedBall v₀ r
  have hmap : Set.MapsTo F B B :=
    fun _ hx ↦ ball_subset_closedBall (feedback_mapsTo_ball hr hG hR hT hsmall hx)
  let q : ℝ≥0 := ⟨(τ : ℝ) + (τ : ℝ) * (K : ℝ) * (‖v₀‖ + r), by positivity⟩
  have hc : ContractingWith q (hmap.restrict F B B) := by
    refine ⟨NNReal.coe_lt_coe.mp hcontract, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    exact feedback_lipschitz_bound (f := f) hr hG hR hT hL x.property y.property
  have hz : v₀ ∈ B := mem_closedBall_self hr.le
  obtain ⟨v, hv, hvF, _⟩ :=
    ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete hmap hc hz
      (edist_ne_top _ _)
  refine ⟨v, ⟨hv, hvF.symm⟩, ?_⟩
  rintro w ⟨hw, hwF⟩
  have heq : (⟨w, hw⟩ : B) = (⟨v, hv⟩ : B) :=
    hc.fixedPoint_unique' (Subtype.ext hwF.symm) (Subtype.ext hvF)
  exact congrArg Subtype.val heq

section Limits

variable {ι : Type*} {l : Filter ι} {F : ι → V} {A : ι → E → V →L[ℝ] V}
  {t : ι → ℝ≥0}

/-- A fixed first-stage parameter may leave a nonvanishing error below r/2. -/
theorem feedback_eventually_existsUnique_of_error (hr : 0 < r)
    (hG : LipschitzOnWith K G (closedBall v₀ r))
    (hR : dist (G v₀) 0 + (K : ℝ) * r ≤ R)
    (hT : ∀ᶠ i in l, ∀ g ∈ closedBall (0 : E) R, ‖A i g‖ ≤ (t i : ℝ))
    (hL : ∀ᶠ i in l, LipschitzOnWith (t i) (A i) (closedBall (0 : E) R))
    (hf : ∀ᶠ i in l, dist (F i) v₀ < r / 2)
    (ht : Tendsto (fun i ↦ (t i : ℝ)) l (𝓝 0)) :
    ∀ᶠ i in l, ∃! v : V, v ∈ closedBall v₀ r ∧ v = F i + A i (G v) v := by
  have hs : ∀ᶠ i in l, (t i : ℝ) * (‖v₀‖ + r) < r / 2 :=
    (ht.mul_const (‖v₀‖ + r)).eventually_lt_const (by rw [zero_mul]; exact half_pos hr)
  have hc : ∀ᶠ i in l, (t i : ℝ) + (t i : ℝ) * (K : ℝ) * (‖v₀‖ + r) < 1 :=
    (ht.add ((ht.mul_const (K : ℝ)).mul_const (‖v₀‖ + r))).eventually_lt_const
      (by simp)
  filter_upwards [hT, hL, hf, hs, hc] with i hiT hiL hiF hiS hiC
  exact feedback_existsUnique hr hG hR hiT hiL (by linarith only [hiF, hiS]) hiC

/-- Uniformly small return and convergence of the free incident imply eventual
existence of a unique exact solution along any filter of parameters. -/
theorem feedback_eventually_existsUnique (hr : 0 < r)
    (hG : LipschitzOnWith K G (closedBall v₀ r))
    (hR : dist (G v₀) 0 + (K : ℝ) * r ≤ R)
    (hT : ∀ᶠ i in l, ∀ g ∈ closedBall (0 : E) R, ‖A i g‖ ≤ (t i : ℝ))
    (hL : ∀ᶠ i in l, LipschitzOnWith (t i) (A i) (closedBall (0 : E) R))
    (hf : Tendsto F l (𝓝 v₀))
    (ht : Tendsto (fun i ↦ (t i : ℝ)) l (𝓝 0)) :
    ∀ᶠ i in l, ∃! v : V, v ∈ closedBall v₀ r ∧ v = F i + A i (G v) v := by
  apply feedback_eventually_existsUnique_of_error hr hG hR hT hL _ ht
  exact (hf.dist (tendsto_const_nhds (x := v₀))).eventually_lt_const
    (by rw [dist_self]; exact half_pos hr)

end Limits

end FPW
