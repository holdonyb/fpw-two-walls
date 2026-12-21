import FPW.Prelude
import FPW.Contract
import FPW.RingGeometry
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.Connected.LocPathConnected

/-!
Removing a compact disk from an open connected planar set preserves connectivity.
A separating cover would separate a slightly larger circle in the same open set.
Finite induction then allows any pairwise disjoint family of closed disks.
-/

noncomputable section

namespace FPW

open Metric Set

private theorem connected_circle (c : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    IsConnected (sphere c R) := by
  have h := isConnected_range (continuous_circleMap c R)
  rwa [range_circleMap, abs_of_nonneg hR] at h

/-- Each side of a separation having a point beyond the larger circle meets it.
Otherwise that side beyond the circle would already separate the original set. -/
private theorem side_hits_circle {U A B : Set ℂ} {c x : ℂ} {r R : ℝ}
    (hU : IsPreconnected U) (hc : c ∈ U) (hR : 0 < R) (hrR : r < R)
    (hA : IsOpen A) (hB : IsOpen B) (hcov : U \ closedBall c r ⊆ A ∪ B)
    (hsep : ¬ ((U \ closedBall c r) ∩ (A ∩ B)).Nonempty)
    (hx : x ∈ U) (hxa : x ∈ A) (hd : R < dist x c) :
    (sphere c R ∩ A).Nonempty := by
  by_contra hm
  have hcover : U ⊆ (A \ closedBall c R) ∪ (B ∪ ball c R) := by
    intro z hz
    by_cases hzR : dist z c < R
    · exact Or.inr (Or.inr (mem_ball.mpr hzR))
    have hge := le_of_not_gt hzR
    have hzout : z ∉ closedBall c r :=
      fun hz' => (hrR.trans_le hge).not_ge (mem_closedBall.mp hz')
    rcases hcov ⟨hz, hzout⟩ with hza | hzb
    · refine Or.inl ⟨hza, fun h => hm ⟨z, ?_, hza⟩⟩
      exact mem_sphere.mpr ((mem_closedBall.mp h).antisymm hge)
    · exact Or.inr (Or.inl hzb)
  obtain ⟨z, hz, ⟨hza, hzout⟩, hzb | hzin⟩ :=
    hU _ _ (hA.sdiff isClosed_closedBall) (hB.union isOpen_ball) hcover
      ⟨x, hx, hxa, fun h => hd.not_ge (mem_closedBall.mp h)⟩
      ⟨c, hc, Or.inr (mem_ball_self hR)⟩
  · exact hsep ⟨z, ⟨hz, fun h => hzout (closedBall_subset_closedBall hrR.le h)⟩, hza, hzb⟩
  · exact hzout (ball_subset_closedBall hzin)

/-- The disk is contained in the open set, including its whole boundary. -/
theorem isConnected_sdiff_closedBall {U : Set ℂ} (ho : IsOpen U) (hc : IsConnected U)
    {c : ℂ} {r : ℝ} (hsub : closedBall c r ⊆ U) :
    IsConnected (U \ closedBall c r) := by
  rcases lt_or_ge r 0 with hneg | hr
  · rwa [closedBall_eq_empty.mpr hneg, sdiff_empty]
  obtain ⟨δ, hδ, hcollar⟩ := (isCompact_closedBall c r).exists_cthickening_subset_open ho hsub
  rw [cthickening_closedBall hδ.le hr] at hcollar
  have hgap : r < δ + r := lt_add_of_pos_left _ hδ
  have hs {R : ℝ} (hl : r < R) (hu : R ≤ δ + r) :
      sphere c R ⊆ U \ closedBall c r := by
    intro z hz
    refine ⟨hcollar (closedBall_subset_closedBall hu (sphere_subset_closedBall hz)), ?_⟩
    exact fun h => hl.not_ge ((mem_sphere.mp hz) ▸ mem_closedBall.mp h)
  constructor
  · exact (connected_circle c (hr.trans hgap.le)).nonempty.mono (hs hgap le_rfl)
  · rintro A B hA hB hcov ⟨x, hx, hxa⟩ ⟨y, hy, hyb⟩
    by_contra hsep
    have hdx : r < dist x c := lt_of_not_ge fun h => hx.2 (mem_closedBall.mpr h)
    have hdy : r < dist y c := lt_of_not_ge fun h => hy.2 (mem_closedBall.mpr h)
    obtain ⟨R, hrR, hR⟩ := exists_between (lt_min hgap (lt_min hdx hdy))
    obtain ⟨hu, hRx, hRy⟩ := (show R < δ + r ∧ R < dist x c ∧ R < dist y c by
      simpa only [lt_min_iff] using hR)
    have hp : 0 < R := hr.trans_lt hrR
    have hcenter := hsub (mem_closedBall_self hr)
    have hsa := side_hits_circle hc.2 hcenter hp hrR hA hB hcov hsep hx.1 hxa hRx
    have hsb := side_hits_circle hc.2 hcenter hp hrR hB hA
      (by rwa [union_comm]) (by rwa [inter_comm B A]) hy.1 hyb hRy
    obtain ⟨z, hz, hzab⟩ := (connected_circle c hp.le).2 A B hA hB
      ((hs hrR hu.le).trans hcov) hsa hsb
    exact hsep ⟨z, hs hrR hu.le hz, hzab⟩

/-- Remove any finite family of pairwise disjoint closed disks inside an open
connected planar set. Empty index types and zero radii are allowed. -/
theorem isPathConnected_sdiff_iUnion_closedBall {ι : Type*} [Finite ι]
    {U : Set ℂ} (ho : IsOpen U) (hc : IsConnected U) (c : ι → ℂ) (r : ι → ℝ)
    (inside : ∀ i, closedBall (c i) (r i) ⊆ U)
    (hd : Pairwise (fun i j => Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j)))) :
    IsPathConnected (U \ ⋃ i, closedBall (c i) (r i)) := by
  let D := fun i => closedBall (c i) (r i)
  have hfin (s : Set ι) (hs : s.Finite) : IsConnected (U \ ⋃ i ∈ s, D i) := by
    induction s, hs using Set.Finite.induction_on with
    | empty => simpa using hc
    | @insert i s his hs ih =>
      have hop : IsOpen (U \ ⋃ j ∈ s, D j) :=
        ho.sdiff (hs.isClosed_biUnion fun _ _ => isClosed_closedBall)
      have hdis : Disjoint (D i) (⋃ j ∈ s, D j) := by
        simp only [disjoint_iUnion_right]
        exact fun j hj => hd (fun he => his (he.symm ▸ hj))
      rw [biUnion_insert, union_comm, ← sdiff_sdiff]
      exact isConnected_sdiff_closedBall hop ih fun z hz =>
        ⟨inside i hz, disjoint_left.mp hdis hz⟩
  have hopen : IsOpen (U \ ⋃ i, D i) :=
    ho.sdiff (isClosed_iUnion_of_finite fun _ => isClosed_closedBall)
  apply hopen.isConnected_iff_isPathConnected.mp
  simpa only [biUnion_univ] using hfin univ finite_univ

theorem isPathConnected_compl_iUnion_closedBall {ι : Type*} [Finite ι]
    (c : ι → ℂ) (r : ι → ℝ)
    (hd : Pairwise (fun i j => Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j)))) :
    IsPathConnected (⋃ i, closedBall (c i) (r i))ᶜ := by
  simpa only [sdiff_eq, univ_inter] using
    isPathConnected_sdiff_iUnion_closedBall isOpen_univ isConnected_univ c r
      (fun _ => subset_univ _) hd

theorem isConnected_compl_iUnion_closedBall {ι : Type*} [Finite ι]
    (c : ι → ℂ) (r : ι → ℝ)
    (hd : Pairwise (fun i j => Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j)))) :
    IsConnected (⋃ i, closedBall (c i) (r i))ᶜ :=
  (isPathConnected_compl_iUnion_closedBall c r hd).isConnected

/-- A global homeomorphism transports the entire exterior, including points
arbitrarily close to the wall. -/
theorem isPathConnected_exterior_image_ball (e : ℂ ≃ₜ ℂ) (x : ℂ) {r : ℝ} (hr : 0 < r) :
    IsPathConnected (exterior (e '' ball x r)) := by
  have h : IsConnected ((univ : Set ℂ) \ closedBall x r) :=
    isConnected_sdiff_closedBall isOpen_univ isConnected_univ (subset_univ _)
  have hp : IsPathConnected (closedBall x r)ᶜ := by
    apply isClosed_closedBall.isOpen_compl.isConnected_iff_isPathConnected.mp
    simpa only [sdiff_eq, univ_inter] using h
  rw [exterior, ← e.image_closure, closure_ball x hr.ne', ← image_compl_eq e.bijective]
  exact hp.image e.continuous

theorem isConnected_exterior_image_ball (e : ℂ ≃ₜ ℂ) (x : ℂ) {r : ℝ} (hr : 0 < r) :
    IsConnected (exterior (e '' ball x r)) :=
  (isPathConnected_exterior_image_ball e x hr).isConnected

variable {M B : ℝ} {N : ℕ}

/-- The original exterior need only be connected. The whole central obstacle
lies in the protected ball, so every microdisk fits in that exterior. -/
theorem RingGeometry.exterior_pathConnected (h : RingGeometry M B N) {D : Set ℂ}
    (hc : IsConnected (exterior D)) (hb : closure D ⊆ closedBall (0 : ℂ) B) :
    IsPathConnected (exterior (D ∪ ⋃ i : Fin N, ball (ringCenter i) (microRadius M i))) := by
  have hsub (i : Fin N) : closedBall (ringCenter i) (microRadius M i) ⊆ exterior D :=
    fun _ hz hd => disjoint_left.mp (h.center_disjoint i) hz (hb hd)
  have hp := isPathConnected_sdiff_iUnion_closedBall (exterior_open D) hc
    (fun i : Fin N => ringCenter i) (fun i => microRadius M i) hsub h.pairwise_disjoint
  have hcl : closure (⋃ i : Fin N, ball (ringCenter i) (microRadius M i)) =
      ⋃ i : Fin N, closedBall (ringCenter i) (microRadius M i) := by
    rw [closure_iUnion_of_finite]
    exact iUnion_congr fun i => closure_ball (ringCenter i) (h.radius_pos i).ne'
  rw [exterior, closure_union, hcl, compl_union]
  exact hp

theorem RingGeometry.exterior_connected (h : RingGeometry M B N) {D : Set ℂ}
    (hc : IsConnected (exterior D)) (hb : closure D ⊆ closedBall (0 : ℂ) B) :
    IsConnected (exterior (D ∪ ⋃ i : Fin N, ball (ringCenter i) (microRadius M i))) :=
  (h.exterior_pathConnected hc hb).isConnected

/-- A central deformation supported inside the protected ball works for any
positive central radius at most B. This applies separately to either wall. -/
theorem RingGeometry.exterior_image_ball_pathConnected (h : RingGeometry M B N)
    (e : ℂ ≃ₜ ℂ) (hfix : ∀ z : ℂ, B < ‖z‖ → e z = z)
    {r : ℝ} (hr : 0 < r) (hrB : r ≤ B) :
    IsPathConnected (exterior (e '' ball (0 : ℂ) r ∪
      ⋃ i : Fin N, ball (ringCenter i) (microRadius M i))) := by
  apply h.exterior_pathConnected (isConnected_exterior_image_ball e 0 hr)
  rw [← e.image_closure, closure_ball 0 hr.ne']
  rintro _ ⟨z, hz, rfl⟩
  by_contra hout
  have he : B < ‖e z‖ := by
    simpa only [mem_closedBall, dist_zero_right, not_le] using hout
  have heq : e z = z := e.injective (hfix (e z) he)
  exact hout (heq.symm ▸ closedBall_subset_closedBall hrB hz)

/-- Only setwise invariance of the far array is needed to transport the
exterior. Neither pointwise invariance nor compact support is required here. -/
theorem RingGeometry.exterior_image_pathConnected (h : RingGeometry M B N)
    {D : Set ℂ} (hc : IsConnected (exterior D)) (hb : closure D ⊆ closedBall (0 : ℂ) B)
    (e : ℂ ≃ₜ ℂ)
    (hfix : e '' (⋃ i : Fin N, ball (ringCenter i) (microRadius M i)) =
      ⋃ i : Fin N, ball (ringCenter i) (microRadius M i)) :
    IsPathConnected (exterior (e '' D ∪
      ⋃ i : Fin N, ball (ringCenter i) (microRadius M i))) := by
  have hp := (h.exterior_pathConnected hc hb).image e.continuous
  rw [exterior, image_compl_eq e.bijective, e.image_closure, image_union, hfix] at hp
  exact hp

/-- The undeformed disk need only fit inside the protected ball. Its image
may leave that ball if the homeomorphism preserves the array. -/
theorem RingGeometry.exterior_image_ball_of_fixed_array (h : RingGeometry M B N)
    (e : ℂ ≃ₜ ℂ)
    (hfix : e '' (⋃ i : Fin N, ball (ringCenter i) (microRadius M i)) =
      ⋃ i : Fin N, ball (ringCenter i) (microRadius M i))
    {r : ℝ} (hr : 0 < r) (hrB : r ≤ B) :
    IsPathConnected (exterior (e '' ball (0 : ℂ) r ∪
      ⋃ i : Fin N, ball (ringCenter i) (microRadius M i))) := by
  refine h.exterior_image_pathConnected ?_ ?_ e hfix
  · rw [exterior, closure_ball 0 hr.ne']
    simpa only [sdiff_eq, univ_inter] using
      isConnected_sdiff_closedBall isOpen_univ isConnected_univ
        (subset_univ (closedBall (0 : ℂ) r))
  · rw [closure_ball 0 hr.ne']
    exact closedBall_subset_closedBall hrB

end FPW
