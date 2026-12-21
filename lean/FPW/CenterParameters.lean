import FPW.HankelOrders
import FPW.WarpPullback
import FPW.DeformedRadiator
import FPW.CenterArray

/-!
# Fixed central parameters and a common neighborhood for the two marked walls

The radii are the first two positive order-one zeros. The same perturbation
and the same plane homeomorphism mark both walls. Analyticity of the recovered
curves is required only when promoting the domains to analytic Jordan domains.
-/

noncomputable section
namespace FPW.CenterParameters
open Set Metric Filter ModeBanach WarpCylinder
open scoped Real NNReal Topology

local instance : Fact (0 < (2 : ℝ) * π) := ⟨by positivity⟩

abbrev a := besselJ1First
abbrev b := besselJ1Second
abbrev L := Real.log (b / a)
abbrev T := 2 * L
abbrev s : ℕ := 6
abbrev d := deriv besselJ1 b
abbrev C := a * deriv besselJ1 a / d
abbrev R (m : ℕ) := Hankel.order m b / Hankel.order m a
abbrev baseRadius := a * Real.exp T
def A := 10 * (1 + b + baseRadius)

theorem transfer : Transfer L b C R := Hankel.first_two_transfer

theorem ha : 0 < a := besselJ1_first_two.1
theorem hab : a < b := besselJ1_first_two.2.1
theorem hb : 0 < b := transfer.radius
theorem hL : 0 < L := transfer.gap
theorem hT : 0 < T := mul_pos (by norm_num) hL
theorem hs : 4 ≤ s := by decide
theorem ja : besselJ1 a = 0 := besselJ1_first_two.2.2.1
theorem jb : besselJ1 b = 0 := besselJ1_first_two.2.2.2.1
theorem da_ne : deriv besselJ1 a ≠ 0 := besselJ1_first_two.2.2.2.2.1
theorem d_ne : d ≠ 0 := besselJ1_first_two.2.2.2.2.2.1
theorem half_pos : 0 < a / 2 := div_pos ha (by norm_num)
theorem half_lt : a / 2 < a := half_lt_self ha
theorem half_ne : besselJ1 (a / 2) ≠ 0 :=
  besselJ1_first_two.2.2.2.2.2.2.1 _ ⟨half_pos, half_lt⟩

theorem gap_eq : a * Real.exp L = b := by
  rw [L, Real.exp_log (div_pos hb ha), mul_div_cancel₀ _ ha.ne']

theorem baseRadius_eq : baseRadius = b ^ 2 / a := by
  rw [baseRadius, T, two_mul, Real.exp_add, ← mul_assoc, gap_eq,
    L, Real.exp_log (div_pos hb ha), ← mul_div_assoc, sq]

theorem b_lt_baseRadius : b < baseRadius := by
  calc
    b = a * Real.exp L := gap_eq.symm
    _ < a * Real.exp T := mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.mpr (by unfold T; linarith only [hL])) ha

theorem baseRadius_pos : 0 < baseRadius := hb.trans b_lt_baseRadius
theorem hA : 0 < A := by unfold A; linarith only [hb, baseRadius_pos]
theorem hbA : b ≤ A := by unfold A; linarith only [hb, baseRadius_pos]
theorem h2bA : 2 * b < A := by unfold A; linarith only [hb, baseRadius_pos]
theorem h2aA : 2 * a < A := lt_trans (by linarith only [hab]) h2bA
theorem h2RA : 2 * baseRadius < A := by unfold A; linarith only [hb, baseRadius_pos]
theorem hRA : baseRadius < A := by linarith only [h2RA, baseRadius_pos]
theorem h4A : a * Real.exp (2*L) < 4*A := hRA.trans (by linarith only [hA])

abbrev inner (u : Space) := recoveredWall a (ev L 0 s) u
abbrev outer (u : Space) := recoveredWall b (ev L L s) u
abbrev moving (u : Space) := IncidentWallBasis.y a hL.le hs u
abbrev fixed := diskSource 0 (a/2)
abbrev sigma (u : Space) := centerTwoLayers (moving u) fixed
abbrev far (u : Space) := centerTwoLayersFar (moving u) fixed
abbrev point (u : Space) := WarpPullback.pos a (coeff L s u)

theorem fixed_source : HankelArray.CenterSource fixed (2*a) :=
  centerAuxSource ha (by linarith only [ha])

structure GoodShape (u : Space) : Prop where
  defect : IncidentWallBasis.defect L s u < 1/2
  trace : traceBound s * ‖u‖ ≤ 1/8
  gap : (a+b) * (traceBound s * ‖u‖) ≤ (b-a)/4

theorem eventually_good : ∀ᶠ u in 𝓝 (0 : Space), GoodShape u := by
  filter_upwards [IncidentWallBasis.eventually_defect_lt hL.le s (by norm_num : (0:ℝ) < 1/2),
    eventually_small_wall_bounds (X := Space) hab (traceBound s)] with u hu ht
  exact ⟨hu, ht.1, ht.2⟩

variable {u : Space} {e : ℂ ≃ₜ ℂ}

theorem GoodShape.small (h : GoodShape u) : WarpCylinder.Small T s (coeff L s u) :=
  lt_trans h.defect (by norm_num : (1/2:ℝ) < 1)

theorem GoodShape.budget_lt (h : GoodShape u) : budget T s (coeff L s u) < 1/2 := by
  have h₀ := mul_nonneg (Real.exp_pos T).le (budget_nonneg T s (coeff L s u))
  have h₁ : (1 + Real.exp T) * budget T s (coeff L s u) < 1/2 := h.defect
  linarith only [h₀, h₁]

theorem GoodShape.radius_lt (h : GoodShape u) :
    baseRadius * (1 + budget T s (coeff L s u)) < A :=
  lt_trans (mul_lt_mul_of_pos_left (show 1 + budget T s (coeff L s u) < 2 by
    linarith only [h.budget_lt]) baseRadius_pos) (by rw [mul_comm]; exact h2RA)

theorem GoodShape.point_mem (h : GoodShape u) (x : ℝ) (hx : x ∈ Icc 0 T) (t : ℝ) :
    point u x t ∈ ball 0 A :=
  WarpPullback.pos_mem_ball ha (coeff_shapeData hL.le s u) hs h.radius_lt hx t

theorem GoodShape.embedding (h : GoodShape u) :
    Topology.IsClosedEmbedding (chart (T := T) a (coeff L s u)) :=
  chart_embedding ha (coeff_shapeData hL.le s u) hs h.small

theorem GoodShape.moving_source (h : GoodShape u) :
    HankelArray.CenterSource (moving u) (2*a) := by
  refine ⟨(IncidentWallBasis.y_continuous a hL.le hs u).measurable, fun t => ?_⟩
  induction t using QuotientAddGroup.induction_on with
  | _ θ =>
    rw [moving, IncidentWallBasis.y_real]
    refine (IncidentWallBasis.X_inner_norm_upper ha hL.le hs u θ).trans ?_
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by linarith only [h.defect]) ha.le

theorem GoodShape.continuous (h : GoodShape u) (p q : LogCircleL2) :
    Continuous (sigma u p q) := by
  obtain ⟨κ, hκ, hlow⟩ := IncidentWallBasis.exists_y_lower ha hL.le hs
    (u := u) (by linarith only [h.defect])
  exact centerTwoLayers_continuous_global
    (IncidentWallBasis.y_continuous a hL.le hs u) hκ hlow half_pos p q

theorem GoodShape.radiator (h : GoodShape u) (p q : LogCircleL2)
    {H : Set ℂ} (hH : Jordan H) (hw : frontier H = range (inner u)) :
    Radiator 1 H (sigma u p q) (far u p q) :=
  IncidentWallBasis.centerTwoLayers_radiator_jordan ha hL.le hs h.defect h.trace p q hH hw

/-- All uses of the inner and outer walls below refer to the same map e. -/
structure Marked (u : Space) (e : ℂ ≃ₜ ℂ) : Prop where
  good : GoodShape u
  origin : e 0 = 0
  outside : ∀ z : ℂ, 2*A ≤ ‖z‖ → e z = z
  hi : shapeWall e a = inner u
  ho : shapeWall e b = outer u
  bound : closure (shapeDomain e b) ⊆ ball 0 (2*A)
  geometry : AnalyticOnNhd ℝ (inner u) univ → AnalyticOnNhd ℝ (outer u) univ →
    ShapeGeometry A (shapeDomain e a) (shapeDomain e b)

theorem GoodShape.marked (h : GoodShape u) : ∃ e, Marked u e := by
  have hv := smallWallTrace_ev (show 0 ∈ Icc 0 (2*L) from ⟨le_rfl, hT.le⟩)
    (by decide : 3 ≤ s) u
  have hw := smallWallTrace_ev (show L ∈ Icc 0 (2*L) from ⟨hL.le, by linarith only [hL]⟩)
    (by decide : 3 ≤ s) u
  obtain ⟨F, hF, h0, hfix, h₀, h₁⟩ :=
    extend_small_wall_displacements ha hab hbA h.trace h.gap hv hw
  have hhalf : (1/2 : ℝ≥0) < 1 := by norm_num
  have hbound := shape_displacement_bound_of_zero hF hhalf h0 hb hbA
  refine ⟨shapeHomeomorph hF hhalf, h, ?_, ?_,
    shapeWall_eq_recoveredWall hF hhalf a (ev L 0 s) u h₀,
    shapeWall_eq_recoveredWall hF hhalf b (ev L L s) u h₁,
    shapeDomain_closure_in_ball hF hhalf hb hbound,
    shapeGeometry_of_recoveredWalls hF hhalf ha hab hbound (ev L 0 s) (ev L L s) u h₀ h₁⟩
  · rw [shapeHomeomorph_apply, h0, add_zero]
  · intro z hz
    rw [shapeHomeomorph_apply, hfix z hz, add_zero]

theorem eventually_marked : ∀ᶠ u in 𝓝 (0 : Space), ∃ e, Marked u e :=
  eventually_good.mono fun _ h => h.marked

theorem exists_radius : ∃ r : ℝ, 0 < r ∧ ∀ u ∈ closedBall (0 : Space) r, ∃ e, Marked u e := by
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp eventually_marked
  exact ⟨r, hr, fun _ hu => h hu⟩

theorem Marked.half_subset (h : Marked u e) : closedBall 0 (a/2) ⊆ shapeDomain e a :=
  IncidentWallBasis.closedBall_half_subset ha hL.le hs h.good.defect h.origin h.hi

theorem Marked.inner_frontier (h : Marked u e) : frontier (shapeDomain e a) = range (inner u) := by
  rw [← shapeWall_range e ha, h.hi]

theorem Marked.outer_frontier (h : Marked u e) : frontier (shapeDomain e b) = range (outer u) := by
  rw [← shapeWall_range e hb, h.ho]

theorem Marked.inner_bound (h : Marked u e) : closure (shapeDomain e a) ⊆ ball 0 (2*A) :=
  (shapeDomain_nested e ha hab).trans (subset_closure.trans h.bound)

theorem Marked.exterior (h : Marked u e) {x : ℝ} (hx : x ∈ Ioc 0 T) (t : ℝ) :
    point u x t ∈ FPW.exterior (shapeDomain e a) :=
  P_mem_exterior ha hab hL gap_eq hs h.good.small h.hi h.ho hx t

theorem Marked.in_outer (h : Marked u e) {x : ℝ} (hx : x ∈ Ico 0 L) (t : ℝ) :
    point u x t ∈ shapeDomain e b :=
  P_mem_outer ha hab hL gap_eq hs h.good.small h.hi h.ho hx t

theorem Marked.radiator (h : Marked u e) (p q : LogCircleL2) :
    Radiator 1 (shapeDomain e a) (sigma u p q) (far u p q) :=
  IncidentWallBasis.centerTwoLayers_radiator_shape ha hL.le hs h.good.defect h.origin h.hi p q

open WarpPullback

/-- The incident field only has to solve the equation in the observation ball. -/
theorem Marked.local_cylinder (h : Marked u e) {v : Field} (hv : Helmholtz 1 v (ball 0 A))
    (p q : LogCircleL2) :
    WallModes.Cylinder L a s u (U a (coeff L s u) (v + sigma u p q))
      (Ux a (coeff L s u) (v + sigma u p q)) (Uxx a (coeff L s u) (v + sigma u p q))
      (Ut a (coeff L s u) (v + sigma u p q)) (Utt a (coeff L s u) (v + sigma u p q)) ∧
    ContinuousOn (Function.uncurry (Ux a (coeff L s u) (v + sigma u p q))) (Icc L T ×ˢ univ) :=
  WarpPullback.local_cylinder ha hab hL gap_eq hs h.good.small h.hi h.ho
    isOpen_ball h.good.point_mem hv (h.radiator p q)

theorem Marked.terminal (h : Marked u e) {v : Field} (hv : Helmholtz 1 v (ball 0 A))
    {p q : LogCircleL2} (hzero : ∀ t, (v + sigma u p q) (inner u t) = 0)
    {z : StripEndpoint}
    (hz : StripPacked.endpoint s z =
      (fun n => WallModes.mode (U a (coeff L s u) (v + sigma u p q)) n T)) (K : ℕ) :
    WallSolution.Terminal L a s K u z
      (WallModes.mode (U a (coeff L s u) (v + sigma u p q)))
      (WallModes.mode (Ux a (coeff L s u) (v + sigma u p q))) :=
  WarpPullback.local_terminal ha hab hL gap_eq hs h.good.small h.hi h.ho
    isOpen_ball h.good.point_mem hv (h.radiator p q) hzero hz K

theorem GoodShape.inner_mem (h : GoodShape u) (t : ℝ) : inner u t ∈ ball 0 A := by
  have hp := h.point_mem 0 ⟨le_rfl, hT.le⟩ t
  rwa [point, pos, P_inner a hL.le u hs] at hp

theorem GoodShape.outer_mem (h : GoodShape u) (t : ℝ) : outer u t ∈ ball 0 A := by
  have hp := h.point_mem L ⟨hL.le, by unfold T; linarith only [hL]⟩ t
  rwa [point, pos, P_outer a b hL.le gap_eq u hs] at hp

theorem GoodShape.physical (h : GoodShape u) {v : Field} (hv : Helmholtz 1 v (ball 0 A))
    {p q : LogCircleL2} (hzero : ∀ t, (v + sigma u p q) (inner u t) = 0) :
    WallSolution.Physical L a s u
      (WallModes.mode (U a (coeff L s u) (v + sigma u p q)))
      (WallModes.mode (Ux a (coeff L s u) (v + sigma u p q))) := by
  obtain ⟨e, hm⟩ := h.marked
  exact WarpPullback.local_physical ha hab hL gap_eq hs h.small hm.hi hm.ho
    isOpen_ball h.point_mem hv (hm.radiator p q) hzero

theorem GoodShape.Ux_add (h : GoodShape u) {v : Field} (hv : Helmholtz 1 v (ball 0 A))
    (p q : LogCircleL2) {x : ℝ} (hx : x ∈ Ioc 0 T) (t : ℝ) :
    Ux a (coeff L s u) (v + sigma u p q) x t =
      Ux a (coeff L s u) v x t + Ux a (coeff L s u) (sigma u p q) x t := by
  obtain ⟨e, hm⟩ := h.marked
  exact WarpPullback.Ux_add _ _ isOpen_ball hv (hm.radiator p q)
    (h.point_mem x (Ioc_subset_Icc_self hx) t) (hm.exterior hx t)

/-- Shrink once inside any prescribed local condition. The resulting closed
shape ball works even after arbitrary rotations of its elements. -/
theorem exists_rotating_radius {P : Space → Prop} (hp : ∀ᶠ u in 𝓝 (0 : Space), P u) :
    ∃ r : ℝ, 0 < r ∧ ∀ u ∈ closedBall (0 : Space) r,
      P u ∧ GoodShape u ∧ ∀ α, P (rotate α u) ∧ GoodShape (rotate α u) := by
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp (hp.and eventually_good)
  refine ⟨r, hr, fun u hu => ⟨(h hu).1, (h hu).2, fun α => ?_⟩⟩
  apply h
  rwa [mem_closedBall, dist_zero_right, rotate_norm, ← dist_zero_right,
    ← mem_closedBall]

end FPW.CenterParameters
