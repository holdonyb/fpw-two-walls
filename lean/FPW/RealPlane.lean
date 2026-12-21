import FPW.Coordinates
import FPW.Counterexample

/-!
# Statement in Cartesian coordinates

This endpoint has no local definitions in its type. The Laplacian
uses the two Cartesian unit vectors. The radial derivative is the
ordinary derivative in the real radius, holding direction fixed.
-/
noncomputable section
namespace FPW
open Set Cartesian

private theorem coord_strict {D E : Set ℂ} (h : D ⊂ E) : xy '' D ⊂ xy '' E := by
  refine ⟨image_mono h.1, ?_⟩
  intro h'
  apply h.2
  intro x hx
  obtain ⟨y,hy,he⟩ := h' (mem_image_of_mem xy hx)
  exact xy.injective he ▸ hy

/-- The real-plane statement displays the geometry, the fixed incident
wave, both boundary problems and both uniform estimates. -/
theorem real_plane_counterexamples (k : ℝ) (hk : 0 < k) (d : ℝ × ℝ)
    (hd : d.1^2 + d.2^2 = 1) :
    ∃ (D E : Set (ℝ × ℝ)) (s F u : (ℝ × ℝ) → ℂ),
      D.Nonempty ∧ E.Nonempty ∧ D ⊂ E ∧ closure D ⊂ closure E ∧
      (∀ x, u x = Complex.exp (Complex.I * ((k * (d.1*x.1 + d.2*x.2) : ℝ) : ℂ)) + s x) ∧
      (∀ H : Set (ℝ × ℝ), H = D ∨ H = E →
        IsConnected (closure H)ᶜ ∧
        (∃ n : ℕ, ∃ U : Fin n → Set (ℝ × ℝ), H = ⋃ i, U i ∧
          (∀ i, IsOpen (U i) ∧ IsConnected (U i) ∧ Bornology.IsBounded (U i) ∧
            ∃ c : ℝ → ℝ × ℝ, Set.range c = frontier (U i) ∧
              (∀ t, AnalyticAt ℝ c t ∧ deriv c t ≠ 0) ∧
              (∀ t r, c t = c r ↔ ∃ m : ℤ, t - r = m * (2 * Real.pi))) ∧
          (∀ i j, i ≠ j → Disjoint (closure (U i)) (closure (U j)))) ∧
        ContDiffOn ℝ 2 u (closure H)ᶜ ∧
        (∀ x ∈ (closure H)ᶜ,
          fderiv ℝ (fun y => fderiv ℝ u y (1,0)) x (1,0) +
          fderiv ℝ (fun y => fderiv ℝ u y (0,1)) x (0,1) + (k:ℂ)^2 * u x = 0) ∧
        ContinuousOn u Hᶜ ∧ (∀ x ∈ frontier H, u x = 0)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ r ≥ R, ∀ e : ℝ × ℝ, e.1^2 + e.2^2 = 1 →
        Real.sqrt r * ‖deriv (fun t : ℝ => s (t • e)) r -
          Complex.I * (k:ℂ) * s (r • e)‖ < ε) ∧
      (∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ r ≥ R, ∀ e : ℝ × ℝ, e.1^2 + e.2^2 = 1 →
        ‖(Real.sqrt r:ℂ) * Complex.exp (-Complex.I * (k:ℂ) * (r:ℂ)) *
          s (r • e) - F e‖ ≤ C / r) := by
  obtain ⟨D,E,s,F,hD,hE,hn,hm,hDE,hcl,_,hs,ht,_⟩ :=
    physical_counterexamples k hk (z d) (unit hd)
  have cl (X : Set ℂ) : closure (xy '' X) = xy '' closure X :=
    (xy.toHomeomorph.image_closure X).symm
  refine ⟨xy '' D,xy '' E,s ∘ z,F ∘ z,total k (z d) s ∘ z,hn.image _,hm.image _,
    coord_strict hDE,by rw [cl,cl]; exact coord_strict hcl,?_,?_,?_,?_⟩
  · intro x
    simp only [Function.comp_apply,total,planeWave,Cartesian.dot]
  · intro H h
    have hr : ∃ X : Set ℂ, Admissible X ∧ Solution k (z d) X s F ∧ H = xy '' X := by
      rcases h with rfl|rfl
      · exact ⟨D,hD,hs,rfl⟩
      · exact ⟨E,hE,ht,rfl⟩
    obtain ⟨X,hX,hu,rfl⟩ := hr
    refine ⟨(domain hX).1,(domain hX).2,
      hu.pde.1.comp z.contDiff.contDiffOn Cartesian.ext,?_,
      hu.trace.comp z.continuous.continuousOn ?_,fun x hx => hu.wall _ (boundary hx)⟩
    · intro x hx
      have e₁ : z (1,0) = 1 := by simp [z, Complex.equivRealProdCLM_symm_apply]
      have e₂ : z (0,1) = Complex.I := by simp [z, Complex.equivRealProdCLM_symm_apply]
      rw [diff2 hu.pde hx,diff2 hu.pde hx,e₁,e₂]
      exact hu.pde.2 _ (Cartesian.ext hx)
    · exact fun x hx hy => hx ⟨z x,hy,xy.apply_symm_apply _⟩
  · intro ε hε
    obtain ⟨R,hR,h⟩ := hs.outgoing ε hε
    obtain ⟨T,_,hT⟩ := hD.protected
    refine ⟨max R T,hR.trans_le (le_max_left _ _),fun r hr e he => ?_⟩
    have hrr := (le_max_left _ _).trans hr
    have he' := unit he
    have hx : (r:ℂ)*z e ∈ exterior D := hT _ (by
      rw [norm_mul,he',mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hR.trans_le hrr)]
      exact (le_max_right _ _).trans hr)
    have ht' := (hs.pde.1.contDiffAt
      ((exterior_open D).mem_nhds hx)).differentiableAt (by norm_num)
    have hsub := ht'.sub ((contDiff_planeWave (n := 1) k (z d)).differentiable
      (by norm_num) ((r:ℂ)*z e))
    have hd' : DifferentiableAt ℝ s ((r:ℂ)*z e) :=
      hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by simp [total])
    rw [Cartesian.radial hd',Function.comp_apply,map_smul,Complex.real_smul]
    exact h r hrr _ he'
  · obtain ⟨C,R,hC,hR,h⟩ := hs.far
    refine ⟨C,R,hC,hR,fun r hr e he => ?_⟩
    rw [Function.comp_apply,map_smul,Complex.real_smul]
    exact h r hr _ (unit he)

end FPW
end
