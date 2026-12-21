import FPW.CenterReturn
import FPW.ShapeGeometry
import FPW.IncidentWallBasis

/-!
# Radiation for a deformed inner source and an auxiliary circle

A continuous source curve only needs a positive lower bound on chords
relative to the unit circle. The nearest point to an arbitrary receiver
controls the singularity by a translate of an integrable circle weight.
This gives continuity across the source including receivers on the wall.
-/

noncomputable section
namespace FPW

open Set Filter Topology MeasureTheory AddCircle
open scoped Real ENNReal

local instance : Fact (0 < (2 : ℝ) * π) := ⟨by positivity⟩

variable {y : LogTheta → ℂ} {κ : ℝ} {ρ : LogTheta → ℂ} {H : Set ℂ}

/-- At a nearest parameter `u`, the receiver distance dominates half
of every chord from `u`. No differentiable nearest-point selection is needed. -/
theorem deformed_nearest (cy : Continuous y)
    (hy : ∀ u t, κ * ‖fourier 1 u - fourier 1 t‖ ≤ ‖y u - y t‖) (x : ℂ) :
    ∃ u : LogTheta, ∀ t, t ≠ u →
      0 < ‖fourier 1 (u-t) - 1‖ ∧
      (κ/2) * ‖fourier 1 (u-t) - 1‖ ≤ ‖x - y t‖ := by
  obtain ⟨u, _, hu⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (continuous_const.sub cy |>.norm.continuousOn :
      ContinuousOn (fun v => ‖x - y v‖) Set.univ)
  refine ⟨u, fun t ht => ?_⟩
  have he : ‖fourier 1 u - fourier 1 t‖ = ‖fourier 1 (u-t) - 1‖ := by
    simpa only [diskSource, Complex.ofReal_one, one_mul, zero_add] using
      diskSource_chord 0 zero_lt_one u t
  have hp : 0 < ‖fourier 1 u - fourier 1 t‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => ht (fourier_one_injective h).symm))
  have hm : ‖x - y u‖ ≤ ‖x - y t‖ := hu (Set.mem_univ t)
  have hv := norm_sub_le (x - y t) (x - y u)
  rw [sub_sub_sub_cancel_left] at hv
  rw [← he]
  refine ⟨hp, ?_⟩
  linarith [hy u t]

theorem deformed_ae_sep (cy : Continuous y) (hκ : 0 < κ)
    (hy : ∀ u t, κ * ‖fourier 1 u - fourier 1 t‖ ≤ ‖y u - y t‖) (x : ℂ) :
    ∀ᵐ t ∂logCircleMeasure, 0 < ‖x - y t‖ := by
  obtain ⟨u, hu⟩ := deformed_nearest cy hy x
  filter_upwards [logCircle_ae_ne u] with t ht
  exact lt_of_lt_of_le (mul_pos (half_pos hκ) (hu t ht).1) (hu t ht).2

theorem Hankel.raw_deformed_meas (cy : Continuous y) (x : ℂ) :
    Measurable (fun t => raw ‖x - y t‖) :=
  (measurable_of_continuousOn_compl_singleton 0
    raw_radialData.kernel_smooth.continuousOn).comp
      ((continuous_const.sub cy).measurable)

/-- The bound is independent of the receiver `x`. In particular this
keeps control as the singular angular parameter moves. -/
theorem Hankel.raw_deformed_bound (cy : Continuous y) (hκ : 0 < κ)
    (hy : ∀ u t, κ * ‖fourier 1 u - fourier 1 t‖ ≤ ‖y u - y t‖) :
    ∃ C : ℝ, 0 < C ∧
      (∀ x : ℂ, Integrable (fun t => ‖raw ‖x - y t‖‖^2) logCircleMeasure) ∧
      ∀ x : ℂ, (∫ t, ‖raw ‖x - y t‖‖^2 ∂logCircleMeasure) ≤ C := by
  let W := ∫ t, chordWeight t ∂logCircleMeasure
  let A := (Real.sqrt (κ/2))⁻¹
  let major (u t : LogTheta) := radialSize^2 * (1 + A * chordWeight (u-t))
  have hA : 0 < A := by unfold A; positivity
  have hW : 0 ≤ W := integral_nonneg chordWeight_nonneg
  have hi (u : LogTheta) : Integrable (major u) logCircleMeasure :=
    ((integrable_const _).add ((chordWeight_int.comp_sub_left u).const_mul A)).const_mul _
  have hb (x : ℂ) : ∃ u, ∀ᵐ t ∂logCircleMeasure,
      ‖raw ‖x - y t‖‖^2 ≤ major u t := by
    obtain ⟨u, hu⟩ := deformed_nearest cy hy x
    refine ⟨u, ?_⟩
    filter_upwards [logCircle_ae_ne u] with t ht
    obtain ⟨hp, hd⟩ := hu t ht
    have hr := mul_pos (half_pos hκ) hp
    refine (raw_norm_sq (hr.trans_le hd)).trans (mul_le_mul_of_nonneg_left
      (add_le_add_right ?_ _) (sq_nonneg _))
    have hv := one_div_le_one_div_of_le (Real.sqrt_pos.2 hr) (Real.sqrt_le_sqrt hd)
    rw [one_div, one_div, Real.sqrt_mul (half_pos hκ).le, mul_inv] at hv
    exact hv
  have hk (x : ℂ) : Integrable (fun t => ‖raw ‖x - y t‖‖^2) logCircleMeasure := by
    obtain ⟨u, hu⟩ := hb x
    apply (hi u).mono' ((raw_deformed_meas cy x).norm.pow_const 2).aestronglyMeasurable
    filter_upwards [hu] with t ht using (Real.norm_of_nonneg (sq_nonneg _)).le.trans ht
  refine ⟨radialSize^2 * (1 + A * W) + 1, by positivity, hk, fun x => ?_⟩
  obtain ⟨u, hu⟩ := hb x
  refine (integral_mono_ae (hk x) (hi u) hu).trans ?_
  unfold major
  rw [integral_const_mul,
    integral_add (integrable_const _) ((chordWeight_int.comp_sub_left u).const_mul A),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_sub_left_eq_self]
  exact le_add_of_nonneg_right zero_le_one

theorem raw_deformed_memLp (cy : Continuous y) (hκ : 0 < κ)
    (hy : ∀ u t, κ * ‖fourier 1 u - fourier 1 t‖ ≤ ‖y u - y t‖) (x : ℂ) :
    MemLp (fun t => Hankel.raw ‖x - y t‖) 2 logCircleMeasure := by
  obtain ⟨_, _, hi, _⟩ := Hankel.raw_deformed_bound cy hκ hy
  exact (memLp_two_iff_integrable_sq_norm
    (Hankel.raw_deformed_meas cy x).aestronglyMeasurable).mpr (hi x)

theorem raw_deformed_continuous (cy : Continuous y) (hκ : 0 < κ)
    (hy : ∀ u t, κ * ‖fourier 1 u - fourier 1 t‖ ≤ ‖y u - y t‖)
    (hρ : MemLp ρ 2 logCircleMeasure) :
    Continuous (layerField logCircleMeasure y ρ Hankel.raw) := by
  obtain ⟨_, hC, hi, hb⟩ := Hankel.raw_deformed_bound cy hκ hy
  refine continuous_L2_pairing hρ (fun x t => Hankel.raw ‖x - y t‖)
    (Hankel.raw_deformed_meas cy) hC hi hb (fun x => ?_)
  filter_upwards [deformed_ae_sep cy hκ hy x] with t ht
  have hcont : ContinuousAt (fun z : ℂ => ‖z - y t‖) x := by fun_prop
  exact (Hankel.raw_hasDerivAt ht).continuousAt.comp (f := fun z : ℂ => ‖z - y t‖) hcont

theorem physicalH0_deformed_memLp (cy : Continuous y) (hκ : 0 < κ)
    (hy : ∀ u t, κ * ‖fourier 1 u - fourier 1 t‖ ≤ ‖y u - y t‖) (x : ℂ) :
    MemLp (fun t => physicalH0 ‖x - y t‖) 2 logCircleMeasure := by
  simp_rw [physicalH0_eq_raw]
  exact (raw_deformed_memLp cy hκ hy x).const_mul _

theorem physicalH0_deformed_continuous (cy : Continuous y) (hκ : 0 < κ)
    (hy : ∀ u t, κ * ‖fourier 1 u - fourier 1 t‖ ≤ ‖y u - y t‖)
    (hρ : MemLp ρ 2 logCircleMeasure) :
    Continuous (layerField logCircleMeasure y ρ physicalH0) := by
  let z := (1 - Complex.I) / (π : ℂ)
  have he : layerField logCircleMeasure y ρ physicalH0 =
      fun x => z * layerField logCircleMeasure y ρ Hankel.raw x := by
    funext x
    unfold layerField z
    simp_rw [physicalH0_eq_raw, mul_left_comm (ρ _) ((1 - Complex.I) / (π : ℂ)),
      integral_const_mul]
  rw [he]
  exact continuous_const.mul (raw_deformed_continuous cy hκ hy hρ)

theorem physicalH0_deformed_radiator (cy : Continuous y) (hκ : 0 < κ)
    (hy : ∀ u t, κ * ‖fourier 1 u - fourier 1 t‖ ≤ ‖y u - y t‖)
    (hρ : MemLp ρ 2 logCircleMeasure) (hH : range y ⊆ closure H) :
    Radiator 1 H (layerField logCircleMeasure y ρ physicalH0)
      (layerFar logCircleMeasure y ρ physicalGamma) := by
  have src : LayerSource logCircleMeasure y ρ :=
    ⟨cy.measurable, (isCompact_range cy).isBounded, hρ.integrable (by norm_num)⟩
  exact src.radiator_of_continuousOn physicalH0_radialData hH
    (physicalH0_deformed_continuous cy hκ hy hρ).continuousOn

/-- Far field of the same two physical layers used to sample the array. -/
def centerTwoLayersFar (y b : LogTheta → ℂ) (p q : LogCircleL2) : Field :=
  layerFar logCircleMeasure y p physicalGamma + layerFar logCircleMeasure b q physicalGamma

variable {r : ℝ}

theorem centerTwoLayers_continuous_global (cy : Continuous y) (hκ : 0 < κ)
    (hy : ∀ u t, κ * ‖fourier 1 u - fourier 1 t‖ ≤ ‖y u - y t‖)
    (hr : 0 < r) (p q : LogCircleL2) :
    Continuous (centerTwoLayers y (diskSource 0 r) p q) :=
  (physicalH0_deformed_continuous cy hκ hy (Lp.memLp p)).add
    (physicalH0_disk_continuous 0 hr (Lp.memLp q))

/-- Only source containment in the closed obstacle is needed. In
particular no Helmholtz solution inside the obstacle is assumed. -/
theorem centerTwoLayers_radiator (cy : Continuous y) (hκ : 0 < κ)
    (hy : ∀ u t, κ * ‖fourier 1 u - fourier 1 t‖ ≤ ‖y u - y t‖)
    (hr : 0 < r) (hH : range y ⊆ closure H)
    (hb : range (diskSource 0 r) ⊆ closure H) (p q : LogCircleL2) :
    Radiator 1 H (centerTwoLayers y (diskSource 0 r) p q)
      (centerTwoLayersFar y (diskSource 0 r) p q) := by
  have hp := physicalH0_deformed_radiator cy hκ hy (Lp.memLp p)
    (subset_closure : range y ⊆ closure (range y))
  have hq := (diskSource_layer 0 r (Lp.memLp q)).radiator_of_continuousOn
    physicalH0_radialData (subset_closure : range (diskSource 0 r) ⊆ closure (range (diskSource 0 r)))
    (physicalH0_disk_continuous 0 hr (Lp.memLp q)).continuousOn
  have hs := hp.add hq (isCompact_range cy).isBounded
    (isCompact_range (diskSource_continuous 0 r)).isBounded
  have hsub : exterior H ⊆ exterior (range y ∪ range (diskSource 0 r)) :=
    compl_subset_compl.mpr (closure_minimal (union_subset hH hb) isClosed_closure)
  exact ⟨hs.pde.mono hsub, (centerTwoLayers_continuous_global cy hκ hy hr p q).continuousOn,
    hs.rad, hs.far⟩

/-- Boundary and auxiliary-disk form for an arbitrary physical inner wall. -/
theorem centerTwoLayers_radiator_of_wall {a : ℝ} (ha : 0 < a)
    (cy : Continuous y) (hκ : 0 < κ)
    (hy : ∀ u t, κ * ‖fourier 1 u - fourier 1 t‖ ≤ ‖y u - y t‖)
    (hw : range y = frontier H) (hb : Metric.closedBall (0 : ℂ) (a/2) ⊆ H)
    (p q : LogCircleL2) :
    Radiator 1 H (centerTwoLayers y (diskSource 0 (a/2)) p q)
      (centerTwoLayersFar y (diskSource 0 (a/2)) p q) := by
  refine centerTwoLayers_radiator cy hκ hy (half_pos ha) ?_ ?_ p q
  · rw [hw]
    exact frontier_subset_closure
  · have hh := diskSource_range_subset 0 (half_pos ha)
    rw [closure_ball _ (half_pos ha).ne'] at hh
    exact hh.trans (hb.trans subset_closure)

/-- A bounded open connected set with the same boundary as a homeomorphic
disk is that disk. The connected exterior cannot be swallowed by a bounded set. -/
theorem Jordan.eq_shapeDomain_of_frontier {a : ℝ} {e : ℂ ≃ₜ ℂ}
    (hH : Jordan H) (ha : 0 < a)
    (hw : frontier H = frontier (shapeDomain e a)) : H = shapeDomain e a := by
  let D := shapeDomain e a
  have ho : IsOpen D := e.isOpenMap _ Metric.isOpen_ball
  have hc : IsConnected D := (jordan_ball 0 ha).2.1.image e e.continuous.continuousOn
  have hb : Bornology.IsBounded (closure D) := by
    rw [show D = shapeDomain e a from rfl, shapeDomain_closure e ha]
    exact ((isCompact_closedBall (0 : ℂ) a).image e.continuous).isBounded
  have he : IsConnected (exterior D) := isConnected_exterior_image_ball e 0 ha
  have hf : frontier H = frontier D := hw
  have hdis : ∀ x ∈ H, x ∉ frontier D := by
    intro x hx hh
    rw [← hf, hH.1.frontier_eq] at hh
    exact hh.2 hx
  have hs : H ⊆ D := by
    intro x hx
    by_contra hxd
    have hxe : x ∈ exterior D := by
      intro hxcl
      apply hdis x hx
      rw [ho.frontier_eq]
      exact ⟨hxcl, hxd⟩
    have hsub : exterior D ⊆ H := by
      apply he.2.subset_of_closure_inter_subset hH.1 ⟨x, hxe, hx⟩
      rintro z ⟨hz, hez⟩
      by_contra hz'
      apply hez
      apply frontier_subset_closure
      rw [← hf, hH.1.frontier_eq]
      exact ⟨hz, hz'⟩
    apply NormedSpace.unbounded_univ ℝ ℂ
    apply (hb.union hH.2.2.1).subset
    intro z _
    exact or_iff_not_imp_left.mpr fun hz => hsub hz
  refine Set.Subset.antisymm hs ?_
  obtain ⟨x, hx⟩ := hH.2.1.1
  apply hc.2.subset_of_closure_inter_subset hH.1 ⟨x, hs hx, hx⟩
  rintro z ⟨hz, hzd⟩
  by_contra hz'
  have hfz : z ∈ frontier H := by rw [hH.1.frontier_eq]; exact ⟨hz, hz'⟩
  rw [hf, ho.frontier_eq] at hfz
  exact hfz.2 hzd

namespace IncidentWallBasis

open ModeBanach

variable {a L : ℝ} {s : ℕ} {u : ModeBanach.Space}

/-- The extension is used only to determine the bounded side of the wall. -/
theorem exists_inner_homeomorph_lower (ha : 0 < a) (hL : 0 ≤ L) (hs : 4 ≤ s)
    (hu : traceBound s * ‖u‖ ≤ 1/8) :
    ∃ e : ℂ ≃ₜ ℂ, e 0 = 0 ∧ shapeWall e a = recoveredWall a (ev L 0 s) u ∧
      ∀ z w : ℂ, (1/2 : ℝ) * ‖z - w‖ ≤ ‖e z - e w‖ := by
  have ht := smallWallTrace_ev (inner_mem hL) (show 3 ≤ s by omega) u
  have hgap : (a + 3*a) * (traceBound s * ‖u‖) ≤ (3*a - a)/4 := by
    linarith [mul_le_mul_of_nonneg_left hu ha.le]
  obtain ⟨F, hF, h0, _, h₀, _⟩ := extend_small_wall_displacements ha
    (show a < 3*a by linarith) le_rfl hu hgap ht ht
  have hhalf : (1/2 : NNReal) < 1 := by norm_num
  refine ⟨shapeHomeomorph hF hhalf, ?_,
    shapeWall_eq_recoveredWall hF hhalf a (ev L 0 s) u h₀, ?_⟩
  · rw [shapeHomeomorph_apply, h0, add_zero]
  · intro z w
    have hl := shapeHomeomorph_norm_lower hF hhalf z w
    rw [show (1 : ℝ) - ((1/2 : NNReal) : ℝ) = 1/2 by norm_num] at hl
    exact hl

theorem exists_inner_homeomorph (ha : 0 < a) (hL : 0 ≤ L) (hs : 4 ≤ s)
    (hu : traceBound s * ‖u‖ ≤ 1/8) :
    ∃ e : ℂ ≃ₜ ℂ, e 0 = 0 ∧ shapeWall e a = recoveredWall a (ev L 0 s) u := by
  obtain ⟨e, he, hi, _⟩ := exists_inner_homeomorph_lower ha hL hs hu
  exact ⟨e, he, hi⟩

theorem centerTwoLayers_radiator_shape (ha : 0 < a) (hL : 0 ≤ L) (hs : 4 ≤ s)
    (hu : defect L s u < 1/2) {e : ℂ ≃ₜ ℂ} (he : e 0 = 0)
    (hi : shapeWall e a = recoveredWall a (ev L 0 s) u) (p q : LogCircleL2) :
    Radiator 1 (shapeDomain e a) (centerTwoLayers (IncidentWallBasis.y a hL hs u) (diskSource 0 (a/2)) p q)
      (centerTwoLayersFar (IncidentWallBasis.y a hL hs u) (diskSource 0 (a/2)) p q) := by
  obtain ⟨κ, hκ, hy⟩ := exists_y_lower ha hL hs (u := u) (by linarith)
  exact centerTwoLayers_radiator_of_wall ha (y_continuous a hL hs u) hκ hy
    (y_frontier ha hL hs hi) (closedBall_half_subset ha hL hs hu he hi) p q

/-- This form covers every Jordan realization in the wall problem. -/
theorem centerTwoLayers_radiator_jordan (ha : 0 < a) (hL : 0 ≤ L) (hs : 4 ≤ s)
    (hu : defect L s u < 1/2) (ht : traceBound s * ‖u‖ ≤ 1/8)
    (p q : LogCircleL2) (hH : Jordan H)
    (hw : frontier H = range (recoveredWall a (ev L 0 s) u)) :
    Radiator 1 H (centerTwoLayers (IncidentWallBasis.y a hL hs u) (diskSource 0 (a/2)) p q)
      (centerTwoLayersFar (IncidentWallBasis.y a hL hs u) (diskSource 0 (a/2)) p q) := by
  obtain ⟨e, he, hi⟩ := exists_inner_homeomorph ha hL hs ht
  have heq : H = shapeDomain e a := hH.eq_shapeDomain_of_frontier ha (by
    rw [hw, ← shapeWall_range e ha, hi])
  rw [heq]
  exact centerTwoLayers_radiator_shape ha hL hs hu he hi p q

theorem eventually_centerTwoLayers_radiator_jordan (ha : 0 < a) (hL : 0 ≤ L) (hs : 4 ≤ s) :
    ∀ᶠ u : ModeBanach.Space in 𝓝 0, ∀ (p q : LogCircleL2) (H : Set ℂ),
      Jordan H → frontier H = range (recoveredWall a (ev L 0 s) u) →
      Radiator 1 H (centerTwoLayers (IncidentWallBasis.y a hL hs u) (diskSource 0 (a/2)) p q)
        (centerTwoLayersFar (IncidentWallBasis.y a hL hs u) (diskSource 0 (a/2)) p q) := by
  filter_upwards [eventually_defect_lt hL s (by norm_num : (0 : ℝ) < 1/2),
    eventually_small_wall_bounds (X := ModeBanach.Space) (show a < 3*a by linarith)
      (traceBound s)] with u hu ht p q H hH hw
  exact centerTwoLayers_radiator_jordan ha hL hs hu ht.1 p q hH hw

/-- The trace estimate alone controls the two source supports. The extension
fixing the origin loses a factor of two, sufficient for containment in the
closed obstacle, which is all the radiation argument uses. -/
theorem centerTwoLayers_radiator_small (ha : 0 < a) (hL : 0 ≤ L) (hs : 4 ≤ s)
    (ht : traceBound s * ‖u‖ ≤ 1/8) (p q : LogCircleL2) (hH : Jordan H)
    (hw : frontier H = range (recoveredWall a (ev L 0 s) u)) :
    Radiator 1 H
      (centerTwoLayers (IncidentWallBasis.y a hL hs u) (diskSource 0 (a/2)) p q)
      (centerTwoLayersFar (IncidentWallBasis.y a hL hs u) (diskSource 0 (a/2)) p q) := by
  obtain ⟨e, he, hi, hl⟩ := exists_inner_homeomorph_lower ha hL hs ht
  have heq : H = shapeDomain e a := hH.eq_shapeDomain_of_frontier ha (by
    rw [hw, ← shapeWall_range e ha, hi])
  have hy (t : LogTheta) :
      IncidentWallBasis.y a hL hs u t = e ((a : ℂ) * fourier 1 t) := by
    induction t using QuotientAddGroup.induction_on with
    | _ t => rw [y_real a hL hs u t, X_inner a hL hs u t, ← hi, shapeWall_apply, phase_fourier_one]
  have hchord (v t : LogTheta) : a/2 * ‖fourier 1 v - fourier 1 t‖ ≤
      ‖IncidentWallBasis.y a hL hs u v - IncidentWallBasis.y a hL hs u t‖ := by
    rw [hy v, hy t]
    refine le_trans ?_ (hl _ _)
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
    exact le_of_eq (by ring)
  rw [heq]
  refine centerTwoLayers_radiator (y_continuous a hL hs u) (half_pos ha) hchord
    (half_pos ha) ?_ ?_ p q
  · rw [y_frontier ha hL hs hi]
    exact frontier_subset_closure
  · have hh := diskSource_range_subset 0 (half_pos ha)
    rw [closure_ball _ (half_pos ha).ne'] at hh
    rw [shapeDomain_closure e ha]
    intro z hz
    have hz' := hh hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz'
    refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hl' := hl (e.symm z) 0
    rw [e.apply_symm_apply, he, sub_zero, sub_zero] at hl'
    linarith

/-- The wall problem uses this form, with unrestricted square-integrable
densities depending on the particular incident field. -/
theorem centerTwoLayers_outgoing (ha : 0 < a) (hL : 0 ≤ L) (hs : 4 ≤ s)
    (ht : traceBound s * ‖u‖ ≤ 1/8) (p q : LogCircleL2) (hH : Jordan H)
    (hw : frontier H = range (recoveredWall a (ev L 0 s) u)) :
    ∃ F, Radiator 1 H
      (centerTwoLayers (IncidentWallBasis.y a hL hs u) (diskSource 0 (a/2)) p q) F :=
  ⟨_, centerTwoLayers_radiator_small ha hL hs ht p q hH hw⟩

end IncidentWallBasis

end FPW
