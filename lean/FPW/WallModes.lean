import FPW.WallOrbit
import FPW.RegularPolar

/-!
# Physical data for the modal equations on the real cylinder

The scalar field and its first and second derivatives are unbundled.
No derivative is prescribed at the inner edge. The finite outer slopes,
when needed, are handled separately by the mixed terminal construction.
-/

noncomputable section
namespace FPW.WallModes

open Set WarpCylinder ModeBanach
open scoped Real

abbrev Function2 := ℝ → ℝ → ℂ

def region (T : ℝ) : Set (ℝ × ℝ) := Ioo 0 T ×ˢ univ
def closedRegion (T : ℝ) : Set (ℝ × ℝ) := Icc 0 T ×ˢ univ

structure Cylinder (L a : ℝ) (q : ℕ) (g : Space)
    (U Ux Uxx Ut Utt : Function2) : Prop where
  cont : ContinuousOn (Function.uncurry U) (closedRegion (2*L))
  cont_x : ContinuousOn (Function.uncurry Ux) (region (2*L))
  cont_xx : ContinuousOn (Function.uncurry Uxx) (region (2*L))
  cont_t : ContinuousOn (Function.uncurry Ut) (region (2*L))
  cont_tt : ContinuousOn (Function.uncurry Utt) (region (2*L))
  deriv_x : ∀ x ∈ Ioo 0 (2*L), ∀ t, HasDerivAt (fun y => U y t) (Ux x t) x
  deriv_xx : ∀ x ∈ Ioo 0 (2*L), ∀ t, HasDerivAt (fun y => Ux y t) (Uxx x t) x
  deriv_t : ∀ x ∈ Ioo 0 (2*L), ∀ t, HasDerivAt (U x) (Ut x t) t
  deriv_tt : ∀ x ∈ Ioo 0 (2*L), ∀ t, HasDerivAt (Ut x) (Utt x t) t
  period : ∀ x ∈ Icc 0 (2*L), Function.Periodic (U x) (2*π)
  equation : ∀ x ∈ Ioo 0 (2*L), ∀ t,
    Uxx x t + Utt x t + (‖P₁ a (coeff L q g) (coord x t)‖ ^ 2 : ℝ) • U x t = 0

/-- Signed physical coefficient, with the phase exp(-int). -/
def mode (U : Function2) (n : ℤ) (x : ℝ) : ℂ := RegularFourier.mean n (U x)

end FPW.WallModes
