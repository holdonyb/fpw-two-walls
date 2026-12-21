import FPW.Counterexample

/-!
# A fully expanded statement of the collision

The two total fields are displayed with the unit plane wave and a single
common scattered field. All differential operators are taken over the real
plane. The angular data and radiation remainder use the same convention for
each obstacle.
-/

noncomputable section
namespace FPW

open Set

/-- Physical witnesses at every prescribed positive wavenumber and unit
direction. The statement exposes the regularity of every Jordan curve,
both exterior equations, both Dirichlet traces, uniform radiation and the
common complex far-field expansion. -/
theorem explicit_counterexamples (k : ℝ) (hk : 0 < k) (d : ℂ) (hd : ‖d‖ = 1) :
    ∃ (D E : Set ℂ) (s F u v : ℂ → ℂ),
      D.Nonempty ∧ E.Nonempty ∧ D ⊂ E ∧ closure D ⊂ closure E ∧
      (∀ H : Set ℂ, H = D ∨ H = E →
        IsConnected ((closure H)ᶜ) ∧
        ∃ n : ℕ, ∃ U : Fin n → Set ℂ, H = ⋃ i, U i ∧
          (∀ i, IsOpen (U i) ∧ IsConnected (U i) ∧ Bornology.IsBounded (U i) ∧
            ∃ c : ℝ → ℂ, Set.range c = frontier (U i) ∧
              (∀ t, AnalyticAt ℝ c t ∧ deriv c t ≠ 0) ∧
              (∀ t r, c t = c r ↔ ∃ m : ℤ, t - r = m * (2 * Real.pi))) ∧
          (∀ i j, i ≠ j → Disjoint (closure (U i)) (closure (U j)))) ∧
      (∀ x, u x = Complex.exp (Complex.I * ((k * ((star d) * x).re : ℝ) : ℂ)) + s x) ∧
      (∀ x, v x = Complex.exp (Complex.I * ((k * ((star d) * x).re : ℝ) : ℂ)) + s x) ∧
      (ContDiffOn ℝ 2 u (closure D)ᶜ ∧
        (∀ x ∈ (closure D)ᶜ,
          fderiv ℝ (fun y => fderiv ℝ u y 1) x 1 +
          fderiv ℝ (fun y => fderiv ℝ u y Complex.I) x Complex.I + (k : ℂ)^2 * u x = 0) ∧
        ContinuousOn u Dᶜ ∧ (∀ x ∈ frontier D, u x = 0)) ∧
      (ContDiffOn ℝ 2 v (closure E)ᶜ ∧
        (∀ x ∈ (closure E)ᶜ,
          fderiv ℝ (fun y => fderiv ℝ v y 1) x 1 +
          fderiv ℝ (fun y => fderiv ℝ v y Complex.I) x Complex.I + (k : ℂ)^2 * v x = 0) ∧
        ContinuousOn v Eᶜ ∧ (∀ x ∈ frontier E, v x = 0)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ r ≥ R, ∀ e : ℂ, ‖e‖ = 1 →
        Real.sqrt r * ‖fderiv ℝ s ((r : ℂ) * e) e -
          Complex.I * (k : ℂ) * s ((r : ℂ) * e)‖ < ε) ∧
      (∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ r ≥ R, ∀ e : ℂ, ‖e‖ = 1 →
        ‖(Real.sqrt r : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (r : ℂ)) *
          s ((r : ℂ) * e) - F e‖ ≤ C / r) := by
  obtain ⟨D, E, s, F, hD, hE, hn, hm, hDE, hcl, _, h₁, h₂, _⟩ :=
    physical_counterexamples k hk d hd
  refine ⟨D, E, s, F, total k d s, total k d s, hn, hm, hDE, hcl, ?_, fun _ => rfl, fun _ => rfl,
    ⟨h₁.pde.1, h₁.pde.2, h₁.trace, h₁.wall⟩, ⟨h₂.pde.1, h₂.pde.2, h₂.trace, h₂.wall⟩,
    h₁.outgoing, h₁.far⟩
  rintro H (rfl | rfl)
  · exact hD
  · exact hE

end FPW

end
