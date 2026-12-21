import FPW.FocusArray
import FPW.HankelArrayPlane

/-!
# Uniform focusing by the actual plane-wave response

The amplitude is fixed before choosing the number of disks. The only
geometric data are the radii and centers used by the physical array.
-/

noncomputable section
namespace FPW

open Filter HankelArray MeasureTheory
open scoped Real Topology ENNReal

/-- This error can depend on the fixed amplitude and the observation radius. -/
def focusBackgroundError (M A : ℝ) : ℕ → ℝ :=
  focusArrayError M A (planeErrorBound M)

theorem focusBackgroundError_tendsto (M A : ℝ) :
    Tendsto (focusBackgroundError M A) atTop (𝓝 0) :=
  focusArrayError_tendsto _ _ _

/-- Pointwise uniform bound on the closed ball for the physical solution. -/
theorem eventually_focusArrayFree_bound {M : ℝ} (hM : 0 < M) (A : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ X : ℂ, ‖X‖ ≤ A →
      ‖focusArrayFree hM N X - besselV0 X‖ ≤
        2 / √(2 / π) / M + focusBackgroundError M A N :=
  eventually_focus_product_uniform A hM (planeErrorBound_nonneg hM)
    (fun N => response M N (planeSampleBound hM N).tr) (eventually_plane_error hM)

/-- Holding any sufficiently large amplitude fixed, every sufficiently
large finite array gives uniform approximation on the prescribed ball. -/
theorem eventually_focusArrayFree_lt (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℝ in atTop, ∀ hM : 0 < M, ∀ᶠ N : ℕ in atTop, ∀ X : ℂ, ‖X‖ ≤ A →
      ‖focusArrayFree hM N X - besselV0 X‖ < ε := by
  have hm : ∀ᶠ M : ℝ in atTop, 2 / √(2 / π) / M < ε / 2 :=
    (tendsto_id.const_div_atTop (2 / √(2 / π))).eventually_lt_const (half_pos hε)
  filter_upwards [hm] with M hm'
  intro hM
  filter_upwards [eventually_focusArrayFree_bound hM A,
    (focusBackgroundError_tendsto M A).eventually_lt_const (half_pos hε)] with N hb hn
  intro X hX
  exact (hb X hX).trans_lt ((add_lt_add hm' hn).trans_eq (add_halves ε))

theorem eventually_focusArrayFree_lt_nat (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ hM : 0 < (M : ℝ), ∀ᶠ N : ℕ in atTop, ∀ X : ℂ, ‖X‖ ≤ A →
      ‖focusArrayFree hM N X - besselV0 X‖ < ε :=
  tendsto_natCast_atTop_atTop.eventually (eventually_focusArrayFree_lt A hε)

theorem eventually_focusArrayFree_L2 {M : ℝ} (hM : 0 < M) (A : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      eLpNorm (fun X : ℂ => focusArrayFree hM N X - besselV0 X) 2 (focusBallMeasure A) ≤
        focusL2Bound A (2 / √(2 / π) / M + focusBackgroundError M A N) := by
  filter_upwards [eventually_focusArrayFree_bound hM A] with N hb
  exact focusBall_eLpNorm hb

end FPW
