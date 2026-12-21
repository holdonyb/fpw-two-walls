import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Connected.PathConnected

/-! Stand-alone real-plane problem, elaborated before either FPW library. -/
noncomputable section
namespace TwoWallsTest
open Set

abbrev Point := ℝ × ℝ

def unit (d : Point) := d.1 * d.1 + d.2 * d.2 = 1

def admissible (D : Set Point) : Prop :=
  IsConnected (closure D)ᶜ ∧
  ∃ n : ℕ, ∃ V : Fin n → Set Point, (⋃ i, V i) = D ∧
    (∀ i, IsConnected (V i) ∧ IsOpen (V i) ∧ Bornology.IsBounded (V i) ∧
      ∃ c : ℝ → Point, range c = frontier (V i) ∧
        (∀ x, AnalyticAt ℝ c x) ∧ (∀ x, deriv c x ≠ 0) ∧
        (∀ x y, c x = c y ↔ ∃ m : ℤ, x - y = m * (2 * Real.pi))) ∧
    (∀ i j, i ≠ j → Disjoint (closure (V i)) (closure (V j)))

def solves (k : ℝ) (d : Point) (D : Set Point) (s F : Point → ℂ) : Prop :=
  let u := fun x : Point =>
    Complex.exp (Complex.I * ((k * (d.1*x.1 + d.2*x.2) : ℝ) : ℂ)) + s x
  ContinuousOn u Dᶜ ∧ (∀ x ∈ frontier D, u x = 0) ∧
    ContDiffOn ℝ 2 u (closure D)ᶜ ∧ (∀ x ∈ (closure D)ᶜ,
      fderiv ℝ (fun y => fderiv ℝ u y (1,0)) x (1,0) +
      fderiv ℝ (fun y => fderiv ℝ u y (0,1)) x (0,1) + (k:ℂ)^2 * u x = 0) ∧
    (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ r ≥ R, ∀ e, unit e →
      Real.sqrt r * ‖deriv (fun t : ℝ => s (t • e)) r -
        Complex.I * (k:ℂ) * s (r • e)‖ < ε) ∧
    (∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ r ≥ R, ∀ e, unit e →
      ‖(Real.sqrt r:ℂ) * Complex.exp (-Complex.I * (k:ℂ) * (r:ℂ)) *
        s (r • e) - F e‖ ≤ C / r)

def uniqueAt (k : ℝ) (d : Point) : Prop :=
  ∀ D E s t F G, admissible D → admissible E → solves k d D s F → solves k d E t G →
    (∀ e, unit e → F e = G e) → D = E

def target : Prop := ∀ k : ℝ, 0 < k → ∀ d : Point, unit d → uniqueAt k d

def collision (k : ℝ) (d : Point) : Prop :=
  ∃ D E s F, admissible D ∧ admissible E ∧ D.Nonempty ∧ E.Nonempty ∧
    D ⊂ E ∧ closure D ⊂ closure E ∧ solves k d D s F ∧ solves k d E s F

def answer : Prop := ∀ k : ℝ, 0 < k → ∀ d : Point, unit d → collision k d

theorem defeats {k : ℝ} {d : Point} (hc : collision k d) : ¬ uniqueAt k d := by
  obtain ⟨D,E,s,F,hD,hE,_,_,hne,_,hs,ht⟩ := hc
  exact fun hu => hne.2 (hu D E s s F F hD hE hs ht fun _ _ => rfl).ge

theorem neg (a : answer) : ¬ target :=
  fun h => defeats (a 1 one_pos (1,0) (by simp [unit])) (h 1 one_pos (1,0) (by simp [unit]))

end TwoWallsTest
end
