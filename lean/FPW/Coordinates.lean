import FPW.Difference

/-!
# Coordinates for the original two-dimensional formulation

ℝ × ℝ carries its ordinary real vector-space topology. All circles,
dot products and observation rays are given by the Euclidean formulas.
-/
noncomputable section
namespace FPW.Cartesian
open Set
open scoped Topology

abbrev xy := Complex.equivRealProdCLM
abbrev z := Complex.equivRealProdCLM.symm

theorem unit {e : ℝ × ℝ} (he : e.1^2 + e.2^2 = 1) : ‖z e‖ = 1 := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  simp [z,Complex.equivRealProdCLM_symm_apply,he]

theorem dot (d x : ℝ × ℝ) : ((star (z d)) * z x).re = d.1*x.1 + d.2*x.2 := by
  simp [z,Complex.equivRealProdCLM_symm_apply,Complex.mul_re]

theorem domain {D : Set ℂ} (hD : Admissible D) :
    IsConnected (closure (xy '' D))ᶜ ∧
    ∃ n : ℕ, ∃ U : Fin n → Set (ℝ × ℝ), xy '' D = ⋃ i, U i ∧
      (∀ i, IsOpen (U i) ∧ IsConnected (U i) ∧ Bornology.IsBounded (U i) ∧
        ∃ c : ℝ → ℝ × ℝ, Set.range c = frontier (U i) ∧
          (∀ t, AnalyticAt ℝ c t ∧ deriv c t ≠ 0) ∧
          (∀ t r, c t = c r ↔ ∃ m : ℤ, t - r = m * (2 * Real.pi))) ∧
      (∀ i j, i ≠ j → Disjoint (closure (U i)) (closure (U j))) := by
  obtain ⟨he,n,U,rfl,hj,hsep⟩ := hD
  constructor
  · have h := he.image xy xy.continuous.continuousOn
    rwa [exterior,show xy '' (closure (⋃ i, U i))ᶜ = (closure (xy '' ⋃ i, U i))ᶜ from
      (xy.toHomeomorph.image_compl _).trans (congrArg (fun S : Set (ℝ × ℝ) => Sᶜ) (xy.toHomeomorph.image_closure _))] at h
  refine ⟨n,fun i => xy '' U i,image_iUnion,?_,?_⟩
  · intro i
    obtain ⟨ho,hc,hb,c,hc',hr,hper⟩ := hj i
    refine ⟨xy.toHomeomorph.isOpenMap _ ho,hc.image _ xy.continuous.continuousOn,
      xy.lipschitz.isBounded_image hb,xy ∘ c,?_,?_,?_⟩
    · rw [Set.range_comp,hc']
      exact xy.toHomeomorph.image_frontier _
    · intro t
      have ha := (hr t).1
      have h := xy.hasFDerivAt.comp_hasDerivAt t ha.differentiableAt.hasDerivAt
      refine ⟨(xy.analyticAt _).comp ha,?_⟩
      rw [h.deriv]
      exact fun h0 => (hr t).2 (xy.injective (h0.trans xy.map_zero.symm))
    · exact fun t r => xy.injective.eq_iff.trans (hper t r)
  · intro i j hij
    have e (i : Fin n) : closure (xy '' U i) = xy '' closure (U i) :=
      (xy.toHomeomorph.image_closure _).symm
    rw [e i,e j]
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,heq⟩
    exact disjoint_left.mp (hsep i j hij) hx (xy.injective heq ▸ hy)

theorem ext {D : Set ℂ} : MapsTo z (closure (xy '' D))ᶜ (exterior D) := by
  intro x hx hh
  have h : xy '' closure D = closure (xy '' D) := xy.toHomeomorph.image_closure D
  apply hx
  rw [← h]
  exact ⟨z x,hh,xy.apply_symm_apply _⟩

theorem boundary {D : Set ℂ} : MapsTo z (frontier (xy '' D)) (frontier D) := by
  intro x hx
  have h : xy '' frontier D = frontier (xy '' D) := xy.toHomeomorph.image_frontier D
  rw [← h] at hx
  obtain ⟨a,ha,rfl⟩ := hx
  simpa only [z,xy,ContinuousLinearEquiv.symm_apply_apply]

theorem diff2 {u : Field} {D : Set ℂ} {k : ℝ} (hu : Helmholtz k u (exterior D))
    {x : ℝ × ℝ} (hx : x ∈ (closure (xy '' D))ᶜ) (e : ℝ × ℝ) :
    fderiv ℝ (fun y => fderiv ℝ (u ∘ z) y e) x e = second u (z e) (z x) := by
  have h := hu.1.contDiffAt ((exterior_open D).mem_nhds (ext hx))
  have h₂ : ContDiffAt ℝ 1 (fun y => fderiv ℝ u y (z e)) (z x) :=
    (h.fderiv_right (by norm_num)).clm_apply contDiffAt_const
  have h₃ := (h₂.differentiableAt (by norm_num)).hasFDerivAt.comp x z.hasFDerivAt
  have eq : (fun y => fderiv ℝ (u ∘ z) y e) =ᶠ[𝓝 x] (fun y => fderiv ℝ u (z y) (z e)) := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
    have hy' := hu.1.contDiffAt ((exterior_open D).mem_nhds (ext hy))
    rw [(((hy'.differentiableAt (by norm_num)).hasFDerivAt).comp y z.hasFDerivAt).fderiv]
    rfl
  rw [eq.fderiv_eq]
  exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℂ => L e) h₃.fderiv

theorem radial {s : Field} {r : ℝ} {e : ℝ × ℝ} (hs : DifferentiableAt ℝ s ((r:ℂ) * z e)) :
    deriv (fun t : ℝ => (s ∘ z) (t • e)) r = fderiv ℝ s ((r:ℂ) * z e) (z e) := by
  have ht : HasDerivAt (fun t : ℝ => z (t • e)) (z e) r := by
    simpa only [map_smul,one_smul] using ((hasDerivAt_id' r).smul_const (z e))
  have he : z (r • e) = (r:ℂ) * z e := by rw [map_smul,Complex.real_smul]
  rw [← he] at hs ⊢
  exact (hs.hasFDerivAt.comp_hasDerivAt r ht).deriv

end FPW.Cartesian
end
