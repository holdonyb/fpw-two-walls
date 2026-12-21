import FPW.FocusRadiator
import FPW.HankelArrayInverse

/-!
# The actual response of the finite array

The input is the positive incident trace. The minus sign needed for
Dirichlet cancellation is already part of `HankelArray.response`.
-/

noncomputable section
namespace FPW

open Filter HankelArray
open scoped Real Topology

variable {M A : ℝ} {N : ℕ}

/-- Scattered field produced by an arbitrary trace on the array. -/
def focusArrayResponse (M : ℝ) (N : ℕ) (y : Traces N) : Field :=
  focusDensityField M (response M N y)

/-- The same response as a complex-linear, field-valued map. -/
def focusArrayMap (M : ℝ) (N : ℕ) : Traces N →ₗ[ℂ] Field :=
  (focusDensityMap M N).comp (response M N).toLinearMap

@[simp] theorem focusArrayMap_apply (M : ℝ) (y : Traces N) :
    focusArrayMap M N y = focusArrayResponse M N y := rfl

theorem focusArrayResponse_radiator (M : ℝ) (y : Traces N) :
    Radiator 1 (microArray M N) (focusArrayResponse M N y)
      (focusDensityFar M (response M N y)) :=
  focusDensityField_radiator M (response M N y)

theorem focusArrayMap_outgoing (M : ℝ) (y : Traces N) :
    ∃ G, Radiator 1 (microArray M N) (focusArrayMap M N y) G :=
  ⟨_, focusArrayResponse_radiator M y⟩

theorem focusArrayResponse_continuous (M : ℝ) (y : Traces N) :
    Continuous (focusArrayResponse M N y) :=
  focusDensityField_continuous M (response M N y)

theorem focusArrayResponse_helmholtz (hs : FocusSeparation M A N) (hA : 0 ≤ A)
    (y : Traces N) :
    Helmholtz 1 (focusArrayResponse M N y) (Metric.ball (0 : ℂ) (A + 1)) :=
  focusDensityField_helmholtz hs hA (response M N y)

def focusArrayConstant (M A : ℝ) : ℝ :=
  focusResponseConstant A (totalBound M) (meanResponseBound M)

theorem focusArrayConstant_nonneg (hM : 0 < M) (hA : 0 ≤ A) :
    0 ≤ focusArrayConstant M A :=
  focusResponseConstant_nonneg hA (totalBound_nonneg hM) (meanResponseBound_nonneg hM)

/-- The input norm is the unnormalized Euclidean sum of the trace norms. -/
theorem focusArrayResponse_bound (h : Ready M N) (hs : FocusSeparation M A N)
    (y : Traces N) {X : ℂ} (hX : ‖X‖ ≤ A) :
    ‖focusArrayResponse M N y X‖ ≤ focusArrayConstant M A / √(N : ℝ) * ‖y‖ :=
  focus_response_bound h.count hs hX y (response M N y)
    (response_bound h y) (response_mean_bound h y)

theorem eventually_focusArrayResponse_bound (hM : 0 < M) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ (y : Traces N) (X : ℂ), ‖X‖ ≤ A →
      ‖focusArrayResponse M N y X‖ ≤ C / √(N : ℝ) * ‖y‖ :=
  eventually_focus_response_bound hM hA (response M) (eventually_response_bounds hM)

/-- Continuous evaluation at any point in the closed observation ball. -/
def focusArrayEval (h : Ready M N) (hs : FocusSeparation M A N)
    {X : ℂ} (hX : ‖X‖ ≤ A) : Traces N →L[ℂ] ℂ :=
  focusTraceEval hs hX (response M N) (fun y => focusArrayResponse_bound h hs y hX)

@[simp] theorem focusArrayEval_apply (h : Ready M N) (hs : FocusSeparation M A N)
    {X : ℂ} (hX : ‖X‖ ≤ A) (y : Traces N) :
    focusArrayEval h hs hX y = focusArrayResponse M N y X := rfl

theorem norm_focusArrayEval_le (h : Ready M N) (hs : FocusSeparation M A N)
    {X : ℂ} (hX : ‖X‖ ≤ A) :
    ‖focusArrayEval h hs hX‖ ≤ focusArrayConstant M A / √(N : ℝ) :=
  (focusArrayEval h hs hX).opNorm_le_bound
    (div_nonneg (focusArrayConstant_nonneg h.pos ((norm_nonneg X).trans hX))
      (Real.sqrt_nonneg _))
    (fun y => focusArrayResponse_bound h hs y hX)

/-- For a sampled incident field, the `√N` from sampling cancels exactly. -/
theorem focusArrayResponse_sample_bound (h : Ready M N) (hs : FocusSeparation M A N)
    {f : Field} {B : ℝ} (s : SampleBound M N f B) {X : ℂ} (hX : ‖X‖ ≤ A) :
    ‖focusArrayResponse M N s.tr X‖ ≤ focusArrayConstant M A * B := by
  have hc := focusArrayConstant_nonneg h.pos ((norm_nonneg X).trans hX)
  have hn : 0 < (N : ℝ) := by exact_mod_cast h.count
  refine (focusArrayResponse_bound h hs s.tr hX).trans ?_
  calc
    _ ≤ focusArrayConstant M A / √(N : ℝ) * (√(N : ℝ) * B) :=
      mul_le_mul_of_nonneg_left s.tr_norm (div_nonneg hc (Real.sqrt_nonneg _))
    _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ (by positivity : √(N : ℝ) ≠ 0)]

/-- The actual plane wave plus its scattered field, divided by the gain. -/
def focusArrayFree (hM : 0 < M) (N : ℕ) (X : ℂ) : ℂ :=
  focusFree M N (planeWave 1 1 X) (focusArrayResponse M N (planeSampleBound hM N).tr X)

theorem focusArrayFree_helmholtz (hM : 0 < M) (hs : FocusSeparation M A N) (hA : 0 ≤ A) :
    Helmholtz 1 (focusArrayFree hM N) (Metric.ball (0 : ℂ) (A + 1)) :=
  ((planeWave_helmholtz 1 (norm_one : ‖(1 : ℂ)‖ = 1) _).add
    (focusArrayResponse_helmholtz hs hA (planeSampleBound hM N).tr) Metric.isOpen_ball).smul
      (focusLambda M N)⁻¹

theorem focusArrayFree_scale (hM : 0 < M) (N : ℕ) :
    focusLambda M N • focusArrayFree hM N =
      planeWave 1 1 + focusArrayMap M N (planeSampleBound hM N).tr := by
  funext X
  change focusLambda M N • ((focusLambda M N)⁻¹ •
    (planeWave 1 1 X + focusArrayResponse M N (planeSampleBound hM N).tr X)) = _
  rw [smul_inv_smul₀ (focusLambda_ne_zero hM N)]
  rfl

end FPW
