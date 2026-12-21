import FPW.Feedback

/-!
# PI525 §3. From the array and centre estimates to exact feedback

The array space may depend on the number of discs. The estimates for each fixed
amplitude need not be uniform in that amplitude. All choices are made in the
order M first, then N.
-/

open Metric Filter
open scoped NNReal Topology

namespace FPW

/-- Size of the return to an array of N discs, with the radius factor absorbed
in the constant. Only positive N are used in the final construction. -/
noncomputable def feedbackRate (C : ℝ≥0) (N : ℕ) : ℝ≥0 :=
  ⟨(C : ℝ) / Real.sqrt (N : ℝ), by positivity⟩

theorem feedbackRate_tendsto (C : ℝ≥0) :
    Tendsto (fun N : ℕ ↦ (feedbackRate C N : ℝ)) atTop (𝓝 0) := by
  have hs : Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  exact hs.const_div_atTop (C : ℝ)

variable {E V : Type*} [NormedAddCommGroup E] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The bounded array response multiplies both centre estimates by its norm bound. -/
theorem feedback_comp_bounds {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {K : Z →L[ℝ] V} {P : E → V →L[ℝ] Z} {D : Set E} {B t : ℝ≥0}
    (hK : ‖K‖ ≤ (B : ℝ)) (hP : ∀ g ∈ D, ‖P g‖ ≤ (t : ℝ))
    (hL : LipschitzOnWith t P D) :
    (∀ g ∈ D, ‖K.comp (P g)‖ ≤ ((B * t : ℝ≥0) : ℝ)) ∧
      LipschitzOnWith (B * t) (fun g ↦ K.comp (P g)) D := by
  constructor
  · intro g hg
    rw [NNReal.coe_mul]
    exact (K.opNorm_comp_le (P g)).trans
      (mul_le_mul hK (hP g hg) (norm_nonneg _) B.coe_nonneg)
  · apply LipschitzOnWith.of_dist_le_mul
    intro g hg h hh
    change dist (K.comp (P g)) (K.comp (P h)) ≤ _
    rw [dist_eq_norm, ← ContinuousLinearMap.comp_sub, NNReal.coe_mul, mul_assoc]
    have hd := hL.dist_le_mul g hg h hh
    rw [dist_eq_norm (P g) (P h)] at hd
    exact (K.opNorm_comp_le (P g - P h)).trans
      (mul_le_mul hK hd (norm_nonneg _) B.coe_nonneg)

section Array

variable [CompleteSpace V]
  {Y : ℕ → Type*} [∀ N, NormedAddCommGroup (Y N)] [∀ N, NormedSpace ℝ (Y N)]
  {K : ℕ → (N : ℕ) → Y N →L[ℝ] V}
  {P : ℕ → (N : ℕ) → E → V →L[ℝ] Y N}
  {G : V → E} {v₀ : V} {r R : ℝ} {L : ℝ≥0}
  {F : ℕ → ℕ → V} {B C : ℕ → ℝ≥0} {C₀ : ℝ} {e : ℕ → ℕ → ℝ}
  (hr : 0 < r) (hG : LipschitzOnWith L G (closedBall v₀ r))
  (hR : dist (G v₀) 0 + (L : ℝ) * r ≤ R)
  (he : ∀ᶠ M in atTop, Tendsto (e M) atTop (𝓝 0))
  (hb : ∀ᶠ M in atTop, ∀ᶠ N in atTop,
    ‖K M N‖ ≤ (B M : ℝ) ∧
    (∀ g ∈ closedBall (0 : E) R, ‖P M N g‖ ≤ (feedbackRate (C M) N : ℝ)) ∧
    LipschitzOnWith (feedbackRate (C M) N) (P M N) (closedBall (0 : E) R) ∧
    dist (F M N) v₀ ≤ C₀ / (M : ℝ) + e M N)

include hr hG hR he hb

/-- Every sufficiently large fixed amplitude works for all sufficiently large
arrays. The threshold for the array size may depend on the amplitude. -/
theorem feedbackAssembly_eventually :
    ∀ᶠ M in atTop, ∀ᶠ N in atTop,
      ∃! v : V, v ∈ closedBall v₀ r ∧ v = F M N + K M N (P M N (G v) v) := by
  have hfirst : ∀ᶠ M : ℕ in atTop, C₀ / (M : ℝ) < r / 4 :=
    (tendsto_natCast_atTop_atTop.const_div_atTop C₀).eventually_lt_const (by positivity)
  filter_upwards [hfirst, he, hb] with M hM heM hbM
  let A : ℕ → E → V →L[ℝ] V := fun N g ↦ (K M N).comp (P M N g)
  let t : ℕ → ℝ≥0 := fun N ↦ B M * feedbackRate (C M) N
  have hboth : ∀ᶠ N in atTop,
      (∀ g ∈ closedBall (0 : E) R, ‖A N g‖ ≤ (t N : ℝ)) ∧
      LipschitzOnWith (t N) (A N) (closedBall (0 : E) R) := by
    filter_upwards [hbM] with N hN
    exact feedback_comp_bounds hN.1 hN.2.1 hN.2.2.1
  have hf : ∀ᶠ N in atTop, dist (F M N) v₀ < r / 2 := by
    filter_upwards [hbM, heM.eventually_lt_const (show 0 < r / 4 by positivity)] with N hN heN
    exact hN.2.2.2.trans_lt (by linarith only [hM, heN])
  have ht : Tendsto (fun N ↦ (t N : ℝ)) atTop (𝓝 0) := by
    simpa only [t, NNReal.coe_mul, mul_zero] using
      (feedbackRate_tendsto (C M)).const_mul (B M : ℝ)
  exact feedback_eventually_existsUnique_of_error (A := A) (t := t) hr hG hR
    (hboth.mono fun _ h ↦ h.1) (hboth.mono fun _ h ↦ h.2) hf ht

/-- Choose one positive finite amplitude and retain any eventual geometric
constraints, such as separation and avoidance of the central ball. -/
theorem feedbackAssembly_exists {Geo : ℕ → ℕ → Prop}
    (hGeo : ∀ᶠ M in atTop, ∀ᶠ N in atTop, Geo M N) :
    ∃ M : ℕ, 0 < M ∧ ∀ᶠ N in atTop, 0 < N ∧ Geo M N ∧
      ∃! v : V, v ∈ closedBall v₀ r ∧ v = F M N + K M N (P M N (G v) v) := by
  have hsol := feedbackAssembly_eventually hr hG hR he hb
  obtain ⟨M, hM, hGM, hSM⟩ := ((eventually_gt_atTop (0 : ℕ)).and (hGeo.and hsol)).exists
  exact ⟨M, hM, (eventually_gt_atTop 0).and (hGM.and hSM)⟩

end Array

end FPW
