import FPW.Prelude
/-!
The outgoing field is represented on the whole plane, without imposing any
equations in the obstacle. Only the values along unit directions at infinity
enter the following two predicates.
-/
noncomputable section
namespace FPW

abbrev Field := ℂ → ℂ

def Sommerfeld (k : ℝ) (s : Field) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ r ≥ R, ∀ e : ℂ, ‖e‖ = 1 →
    Real.sqrt r * ‖fderiv ℝ s ((r : ℂ) * e) e -
      Complex.I * (k : ℂ) * s ((r : ℂ) * e)‖ < ε

def farTrace (k : ℝ) (s : Field) (r : ℝ) (e : ℂ) : ℂ :=
  (Real.sqrt r : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (r : ℂ)) * s ((r : ℂ) * e)

/-- Uniform error of order 1/r after removing the outgoing spherical wave. -/
def FarExpansion (k : ℝ) (s F : Field) : Prop :=
  ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ r ≥ R, ∀ e : ℂ, ‖e‖ = 1 →
    ‖farTrace k s r e - F e‖ ≤ C / r

def SameData (F G : Field) : Prop := ∀ e : ℂ, ‖e‖ = 1 → F e = G e

theorem FarExpansion.unique {k : ℝ} {s F G : Field} (h : FarExpansion k s F)
    (h' : FarExpansion k s G) : SameData F G := by
  obtain ⟨a, r₁, ha, hr₁, hf⟩ := h
  obtain ⟨b, r₂, hb, _, hg⟩ := h'
  intro e he
  by_contra hne
  have hd : 0 < ‖F e - G e‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let r := max (max r₁ r₂) ((a + b) / ‖F e - G e‖ + 1)
  have h₁ : r₁ ≤ r := le_trans (le_max_left _ _) (le_max_left _ _)
  have h₂ : r₂ ≤ r := le_trans (le_max_right _ _) (le_max_left _ _)
  have h₃ : (a + b) / ‖F e - G e‖ + 1 ≤ r := le_max_right _ _
  have hr := lt_of_lt_of_le hr₁ h₁
  have hm : a + b < r * ‖F e - G e‖ := (div_lt_iff₀ hd).mp (by linarith)
  have hle : ‖F e - G e‖ ≤ a / r + b / r := by
    rw [← dist_eq_norm]
    refine (dist_triangle _ (farTrace k s r e) _).trans ?_
    rw [dist_comm (F e), dist_eq_norm, dist_eq_norm]
    exact add_le_add (hf r h₁ e he) (hg r h₂ e he)
  rw [← add_div] at hle
  exact (not_lt_of_ge ((le_div_iff₀ hr).mp hle)) (mul_comm r _ ▸ hm)

end FPW
