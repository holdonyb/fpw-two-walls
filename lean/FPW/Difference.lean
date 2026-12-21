import FPW.Radiation

/-!
# Comparing two solutions of the same direct problem

The difference is continued by zero inside the obstacle. We only use
continuity up to the actual walls, with no derivative traces assumed.
-/
noncomputable section
namespace FPW

open Set Metric Filter
open scoped Topology

theorem Admissible.bounded {D : Set ℂ} (hD : Admissible D) :
    Bornology.IsBounded D := by
  obtain ⟨_,_,_,rfl,h,_⟩ := hD
  exact Bornology.isBounded_iUnion.mpr fun i => (h i).2.2.1

theorem Admissible.protected {D : Set ℂ} (hD : Admissible D) :
    ∃ T : ℝ, 0 < T ∧ ∀ x : ℂ, T ≤ ‖x‖ → x ∈ exterior D := by
  obtain ⟨t,h⟩ := hD.bounded.closure.subset_ball (0 : ℂ)
  refine ⟨max 1 t, lt_of_lt_of_le one_pos (le_max_left _ _), fun x hx hx' => ?_⟩
  exact (not_lt_of_ge ((le_max_right _ _).trans hx)) (mem_ball_zero_iff.mp (h hx'))

namespace Flow
variable {D : Set ℂ} {k : ℝ} {d : ℂ} {s t F G : Field}

open Classical in
def difference (D : Set ℂ) (s t : Field) : Field :=
  Dᶜ.piecewise (s - t) 0

theorem diff_eqOn (D : Set ℂ) (s t : Field) :
    EqOn (difference D s t) (s - t) (exterior D) := by
  intro x hx
  have h : x ∈ Dᶜ := fun hx' => hx (subset_closure hx')
  simp [difference,h]

theorem diff_point (hs : Solution k d D s F) (ht : Solution k d D t G)
    {x : ℂ} (hx : x ∈ frontier D) : (s - t) x = 0 := by
  have h := hs.wall x hx
  have j := ht.wall x hx
  rw [total] at h j
  exact sub_eq_zero.mpr (add_left_cancel (h.trans j.symm))

theorem diff_zero (hD : Admissible D) (hs : Solution k d D s F)
    (ht : Solution k d D t G) : ∀ x ∉ exterior D, difference D s t x = 0 := by
  intro x hx
  by_cases h : x ∈ D
  · simp [difference,h]
  have hf : x ∈ frontier D := hD.isOpen.frontier_eq.symm ▸
    (show x ∈ closure D \ D from ⟨not_not.mp hx,h⟩)
  have hc : x ∈ Dᶜ := h
  simp only [difference, piecewise, if_pos hc]
  exact diff_point hs ht hf

theorem diff_continuous (hD : Admissible D) (hs : Solution k d D s F)
    (ht : Solution k d D t G) : Continuous (difference D s t) := by
  classical
  have h : ContinuousOn (s - t) Dᶜ := by
    refine (hs.trace.sub ht.trace).congr fun x _ => ?_
    simp only [total,Pi.sub_apply]
    abel
  unfold difference
  apply continuousOn_univ.mp
  refine ContinuousOn.piecewise ?_ ?_ continuousOn_const
  · intro x hx
    exact diff_point hs ht (by simpa only [frontier_compl] using hx.2)
  · simpa only [univ_inter,hD.isOpen.isClosed_compl.closure_eq] using h

theorem diff_pde (hs : Solution k d D s F)
    (ht : Solution k d D t G) : Helmholtz k (difference D s t) (exterior D) := by
  refine (hs.pde.sub ht.pde (exterior_open D)).congr (exterior_open D) fun x hx => ?_
  rw [diff_eqOn D s t hx,Pi.sub_apply]
  simp only [total,add_sub_add_left_eq_sub]

theorem diff_far (hD : Admissible D) (hs : Solution k d D s F)
    (ht : Solution k d D t G) : FarExpansion k (difference D s t) (F - G) := by
  have h : FarExpansion k (s - t) (F - G) := by
    simpa only [neg_one_smul, sub_eq_add_neg] using hs.far.add (ht.far.smul (-1))
  obtain ⟨C,R,hc,hr,h⟩ := h
  obtain ⟨T,_,hT⟩ := hD.protected
  refine ⟨C,max R T,hc,hr.trans_le (le_max_left _ _),fun r hR e he => ?_⟩
  have h₀ := (le_max_left _ _).trans hR
  have hx : (r:ℂ) * e ∈ exterior D := hT _ (by
    rw [norm_mul,he,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hr.trans_le h₀)]
    exact (le_max_right _ _).trans hR)
  rw [farTrace,diff_eqOn D s t hx]
  exact h r h₀ e he

theorem diff_rad (hD : Admissible D) (hs : Solution k d D s F)
    (ht : Solution k d D t G) : Sommerfeld k (difference D s t) := by
  obtain ⟨T,_,hT⟩ := hD.protected
  have h : Sommerfeld k (s - t) := by
    have sm {z Z : Field} (hz : Solution k d D z Z) {x : ℂ} (hx : x ∈ exterior D) :
        DifferentiableAt ℝ z x := by
      have hc := (hz.pde.1.contDiffAt
        ((exterior_open D).mem_nhds hx)).differentiableAt (by norm_num)
      have hsub := hc.sub ((contDiff_planeWave (n := 1) k d).differentiable
        (by norm_num) x)
      exact hsub.congr_of_eventuallyEq (Eventually.of_forall fun z => by simp [total])
    have hh := hs.outgoing.add (ht.outgoing.smul (-1))
      ⟨T,fun x hx => ⟨sm hs (hT x hx),(sm ht (hT x hx)).const_smul (-1:ℂ)⟩⟩
    simpa only [neg_one_smul, sub_eq_add_neg] using hh
  intro ε hε
  obtain ⟨R,hr,h⟩ := h ε hε
  refine ⟨max R T,hr.trans_le (le_max_left _ _),fun r hR e he => ?_⟩
  have h₀ := (le_max_left _ _).trans hR
  have hx : (r:ℂ) * e ∈ exterior D := hT _ (by
    rw [norm_mul,he,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hr.trans_le h₀)]
    exact (le_max_right _ _).trans hR)
  have heq : difference D s t =ᶠ[𝓝 ((r:ℂ)*e)] s-t :=
    (diff_eqOn D s t).eventuallyEq_of_mem ((exterior_open D).mem_nhds hx)
  rw [heq.fderiv_eq,heq.eq_of_nhds]
  exact h r h₀ e he

end Flow
end FPW
