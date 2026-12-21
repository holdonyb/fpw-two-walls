import FPW.ExteriorConnected
import FPW.Scaling

noncomputable section
namespace FPW

open Set Metric

theorem Jordan.pullback {D : Set ℂ} (h : Jordan D) (e : ℂ ≃L[ℝ] ℂ) :
    Jordan (e ⁻¹' D) := by
  obtain ⟨ho,hc,hb,c,hr,ha,hp⟩ := h
  have eq : e ⁻¹' D = e.symm '' D := (congrFun e.toHomeomorph.image_symm D).symm
  refine ⟨ho.preimage e.continuous, eq.symm ▸ hc.image e.symm e.symm.continuous.continuousOn,
    eq.symm ▸ e.symm.lipschitz.isBounded_image hb, e.symm ∘ c, ?_, ?_, ?_⟩
  · rw [range_comp, hr, eq]
    exact e.symm.toHomeomorph.image_frontier D
  · intro t
    have had : HasDerivAt c (deriv c t) t := (ha t).1.differentiableAt.hasDerivAt
    have hcomp : HasDerivAt (e.symm ∘ c) (e.symm (deriv c t)) t :=
      e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t had
    exact ⟨(e.symm.toContinuousLinearMap.analyticAt _).comp (ha t).1,
      hcomp.deriv.symm ▸ (map_ne_zero_iff e.symm e.symm.injective).mpr (ha t).2⟩
  · intro t u
    simp only [Function.comp_apply, e.symm.injective.eq_iff, hp]

theorem Admissible.pullback {D : Set ℂ} (h : Admissible D) (e : ℂ ≃L[ℝ] ℂ) :
    Admissible (e ⁻¹' D) := by
  have cl : ∀ A : Set ℂ, e ⁻¹' closure A = closure (e ⁻¹' A) :=
    e.toHomeomorph.preimage_closure
  obtain ⟨hc,n,U,hu,hJ,hD⟩ := h
  refine ⟨?_,n,fun j => e ⁻¹' U j, ?_,fun j => (hJ j).pullback e, ?_⟩
  · have he : exterior (e ⁻¹' D) = e.symm '' exterior D := by
      rw [show e.symm '' exterior D = e ⁻¹' exterior D from
        congrFun e.toHomeomorph.image_symm (exterior D)]
      simp only [exterior, preimage_compl, cl]
    rw [he]
    exact hc.image _ e.symm.continuous.continuousOn
  · rw [hu, preimage_iUnion]
  · intro i j hn
    rw [← cl, ← cl]
    exact (hD i j hn).preimage e

theorem SharedGeometry.scale {D E : Set ℂ} (h : SharedGeometry D E)
    {k : ℝ} {d : ℂ} (hk : 0 < k) (hd : ‖d‖ = 1) :
    SharedGeometry (coordCLE hk hd ⁻¹' D) (coordCLE hk hd ⁻¹' E) := by
  let e := coordCLE hk hd
  have cl : ∀ S : Set ℂ, e ⁻¹' closure S = closure (e ⁻¹' S) :=
    e.toHomeomorph.preimage_closure
  obtain ⟨H,O,B,hH,hO,hn,⟨z,hz,hz'⟩,rfl,rfl,hsep,n,c,r,hN,hr,hB,hpair⟩ := h
  refine ⟨e ⁻¹' H,e ⁻¹' O,e ⁻¹' B,hH.pullback e,hO.pullback e,?_,?_,rfl,rfl,?_,n,
    fun i => e.symm (c i),fun i => r i / k,hN,fun i => div_pos (hr i) hk,?_,?_⟩
  · rw [←cl]
    exact preimage_mono hn
  · obtain ⟨y,rfl⟩ := e.surjective z
    exact ⟨y,hz,by rw [←cl]; exact hz'⟩
  · rw [←cl,←cl]
    exact hsep.preimage e
  · have hv (x y : ℂ) : dist (e x) y = dist x (e.symm y) * k := by
      rw [dist_eq_norm,dist_eq_norm,← e.apply_symm_apply y,← map_sub,e.symm_apply_apply]
      simp [e, coord, hd,abs_of_pos hk,mul_comm]
    rw [hB,preimage_iUnion]
    refine iUnion_congr fun i => ?_
    ext x
    rw [mem_preimage,mem_ball,mem_ball,hv,lt_div_iff₀ hk]
  · have hc (i : Fin n) : closedBall (e.symm (c i)) (r i / k) = e ⁻¹' closedBall (c i) (r i) := by
      ext x
      have hv : dist (e x) (c i) = dist x (e.symm (c i)) * k := by
        rw [dist_eq_norm,dist_eq_norm,← e.apply_symm_apply (c i),← map_sub,e.symm_apply_apply]
        simp [e,coord,hd,abs_of_pos hk,mul_comm]
      rw [mem_preimage,mem_closedBall,mem_closedBall,hv,le_div_iff₀ hk]
    intro i j hij
    rw [hc,hc]
    exact (hpair i j hij).preimage e

theorem NestedCollision.all (h : NestedCollision 1 1) : AllParameterCounterexamples := by
  obtain ⟨D,E,s,F,hD,hE,hDE,hs,ht,hc⟩ := h
  intro k hk d hd
  let e := coordCLE hk hd
  refine ⟨_,_,_,_,hD.pullback e,hE.pullback e,⟨preimage_mono hDE.1,?_⟩,
    hs.scale hk hd,ht.scale hk hd,hc.scale hk hd⟩
  intro hh
  apply hDE.2
  intro x hx
  obtain ⟨y,rfl⟩ := e.surjective x
  exact @hh y hx

def microArray (M : ℝ) (N : ℕ) : Set ℂ :=
  ⋃ i : Fin N, ball (ringCenter i) (microRadius M i)

theorem microArray_bounded (M : ℝ) (N : ℕ) : Bornology.IsBounded (microArray M N) :=
  Bornology.isBounded_iUnion.mpr fun _ => isBounded_ball

variable {M B : ℝ} {N : ℕ} {D E : Set ℂ}

theorem RingGeometry.admissible (h : RingGeometry M B N) (hc : IsConnected (exterior D))
    (hb : closure D ⊆ closedBall (0:ℂ) B) (hD : Jordan D) : Admissible (D ∪ microArray M N) := by
  let U : Fin N → Set ℂ := fun j => ball (ringCenter j) (microRadius M j)
  let A : Fin (N+1) → Set ℂ := Fin.cases D U
  have hU : ∀ j : Fin N, closure (U j) = microClosedDisk M j :=
    fun j => closure_ball _ (h.radius_pos j).ne'
  have hsep : ∀ j : Fin N, Disjoint (closure (U j)) (closure D) := by
    intro j
    rw [hU]
    exact (h.center_disjoint j).mono_right hb
  refine ⟨h.exterior_connected hc hb, N+1, A, ?_, ?_, ?_⟩
  · ext x
    constructor
    · rintro (hx|hx)
      · exact mem_iUnion.mpr ⟨0,hx⟩
      · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨j.succ,by simpa [A,U] using hj⟩
    · intro hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      induction j using Fin.cases with
      | zero => exact Or.inl hj
      | succ i => exact Or.inr (mem_iUnion.mpr ⟨i,by simpa [A,U] using hj⟩)
  · intro j
    induction j using Fin.cases with
    | zero => exact hD
    | succ i => simpa [A,U] using jordan_ball (ringCenter i) (h.radius_pos i)
  · intro i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact False.elim (hij rfl)
      | succ j => simpa [A] using (hsep j).symm
    | succ i =>
      induction j using Fin.cases with
      | zero => simpa [A] using hsep i
      | succ j =>
        simp only [A,Fin.cases_succ,hU]
        exact h.pairwise_disjoint (fun he => hij (congrArg Fin.succ he))

theorem RingGeometry.strict (h : RingGeometry M B N) (hDE : D ⊂ E)
    (hb : closure E ⊆ closedBall (0:ℂ) B) :
    D ∪ microArray M N ⊂ E ∪ microArray M N := by
  refine ⟨union_subset_union_left _ hDE.1, ?_⟩
  intro hrev
  apply hDE.2
  intro x hx
  rcases hrev (Or.inl hx) with hD|hA
  · exact hD
  · obtain ⟨j,hj⟩ := mem_iUnion.mp hA
    exact False.elim ((Set.disjoint_left.mp (h.center_disjoint j))
      (ball_subset_closedBall hj) (hb (subset_closure hx)))

end FPW
