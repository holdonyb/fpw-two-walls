import FPW.FocusScattering
import FPW.HankelArrayBasic

/-!
# Uniform interior estimates in the array's actual trace and density norms

The Euclidean sum over disks is unnormalized. The constant angular data
gain a factor `1 / √N` on inversion. The nonconstant part is controlled
by the error of the translated far-field expansion on each disk.
-/

noncomputable section
namespace FPW

open Finset MeasureTheory AddCircle Filter
open scoped Real ENNReal Topology
open HankelArray

local instance : Fact (0 < (2 : ℝ) * π) := ⟨by positivity⟩

/-- Interior field with the physical outgoing kernel and the full product density. -/
def focusDensityField (M : ℝ) {N : ℕ} (p : Densities N) (X : ℂ) : ℂ :=
  focusLayerSum physicalH0 M (fun j => CircleSelf.density (p j)) X

def focusKernelConstant (A : ℝ) : ℝ := focusDiskError A (‖focusGamma‖ / 8)

theorem focusKernelConstant_nonneg {A : ℝ} (hA : 0 ≤ A) : 0 ≤ focusKernelConstant A :=
  focusDiskError_nonneg hA (by positivity)

private theorem focus_physical_far (t : ℝ) (ht : 1 ≤ t) :
    ‖physicalH0 t - focusGamma * layerPhase t / (√t : ℂ)‖ ≤
      ‖focusGamma‖ / 8 / (t * √t) := by
  have h := physicalH0_far (zero_lt_one.trans_le ht)
  rw [physicalGamma_eq_focusGamma] at h
  rw [layerPhase, mul_comm Complex.I, div_div, ← mul_assoc]
  exact h

private theorem focus_physical_coeff_pos : 0 < ‖focusGamma‖ / 8 := by
  rw [norm_focusGamma]
  positivity

private theorem focus_physical_continuous {N : ℕ} {M A : ℝ} {X : ℂ}
    (hs : FocusSeparation M A N) (hX : ‖X‖ ≤ A) (j : Fin N) :
    Continuous (focusDiskKernel physicalH0 M j X) :=
  focusDiskKernel_continuous hs hX j
    (fun _ ht => (hasDerivAt_physicalH0 ht).continuousAt.continuousWithinAt)

private theorem focus_physical_error {N : ℕ} {M A : ℝ} {X : ℂ}
    (hs : FocusSeparation M A N) (hX : ‖X‖ ≤ A) (j : Fin N) (t : LogTheta) :
    ‖focusDiskKernel physicalH0 M j X t - focusLeadingKernel j X‖ ≤
      focusKernelConstant A / (ringRadius N * √(ringRadius N)) :=
  focusDiskKernel_error hs hX focus_physical_coeff_pos focus_physical_far j t

private theorem focus_single_response {N : ℕ} {M A : ℝ} {X : ℂ}
    (hs : FocusSeparation M A N) (hX : ‖X‖ ≤ A) (p : Densities N) (j : Fin N) :
    ‖layerField logCircleMeasure (diskSource (ringCenter j) (microRadius M j))
      (CircleSelf.density (p j)) physicalH0 X‖ ≤
      2 * ‖p j‖ * (focusKernelConstant A / (ringRadius N * √(ringRadius N))) +
      ‖(p j).1‖ * (‖focusGamma‖ / √(ringRadius N)) := by
  have hD := focusKernelConstant_nonneg ((norm_nonneg X).trans hX)
  have hr := ringRadius_nonneg N
  have hE : 0 ≤ focusKernelConstant A / (ringRadius N * √(ringRadius N)) := by positivity
  have h := focus_circle_replacement (CircleSelf.density_memLp (p j))
    (focus_physical_continuous hs hX j) hE (focus_physical_error hs hX j)
  rw [CircleSelf.density_mean] at h
  refine (norm_le_norm_sub_add _ ((p j).1 * focusLeadingKernel j X)).trans ?_
  refine add_le_add (h.trans (mul_le_mul_of_nonneg_right (CircleSelf.density_norm_le (p j)) hE)) ?_
  rw [norm_mul, focusLeadingKernel_norm]

/-- Separate the mean and full density, with the exact dependence on N. -/
theorem focusDensityField_bound {N : ℕ} {M A : ℝ} {X : ℂ} (hN : 0 < N)
    (hs : FocusSeparation M A N) (hX : ‖X‖ ≤ A) (p : Densities N) :
    ‖focusDensityField M p X‖ ≤
      (10 * √5 * focusKernelConstant A / (N : ℝ)) * ‖p‖ +
      (√5 * ‖focusGamma‖) * √(∑ j, ‖(p j).1‖ ^ 2) := by
  have hD := focusKernelConstant_nonneg ((norm_nonneg X).trans hX)
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hr := ringRadius_nonneg N
  have hm : (∑ j, ‖(p j).1‖) ≤ √(N : ℝ) * √(∑ j, ‖(p j).1‖ ^ 2) := by
    simpa only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      using Real.sum_mul_le_sqrt_mul_sqrt univ (fun _ : Fin N => 1) (fun j => ‖(p j).1‖)
  unfold focusDensityField focusLayerSum
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun j _ =>
    focus_single_response hs hX p j)).trans ?_)
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← mul_sum]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (HankelArray.sum_norm_le p) (by norm_num : (0 : ℝ) ≤ 2)) (by positivity)).trans ?_
    refine le_of_eq ?_
    rw [ringRadius, Real.sqrt_div hn.le]
    field_simp
    ring
  · refine (mul_le_mul_of_nonneg_right hm (by positivity)).trans ?_
    refine le_of_eq ?_
    rw [ringRadius, Real.sqrt_div hn.le]
    field_simp

def focusResponseConstant (A U V : ℝ) : ℝ :=
  10 * √5 * focusKernelConstant A * U + √5 * ‖focusGamma‖ * V

theorem focusResponseConstant_nonneg {A U V : ℝ} (hA : 0 ≤ A) (hU : 0 ≤ U) (hV : 0 ≤ V) :
    0 ≤ focusResponseConstant A U V := by
  have hd := focusKernelConstant_nonneg hA
  unfold focusResponseConstant
  positivity

/-- Uniform pointwise transfer for arbitrary angular data in the PiLp trace norm. -/
theorem focus_response_bound {N : ℕ} {M A U V : ℝ} {X : ℂ}
    (hN : 0 < N) (hs : FocusSeparation M A N) (hX : ‖X‖ ≤ A)
    (y : Traces N) (p : Densities N)
    (hfull : ‖p‖ ≤ U * ‖y‖)
    (hmeans : √(∑ j, ‖(p j).1‖ ^ 2) ≤ V / √(N : ℝ) * ‖y‖) :
    ‖focusDensityField M p X‖ ≤ focusResponseConstant A U V / √(N : ℝ) * ‖y‖ := by
  have hD := focusKernelConstant_nonneg ((norm_nonneg X).trans hX)
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hnp : (0 : ℝ) < N := zero_lt_one.trans_le hn
  have hsqrt : √(N : ℝ) ≤ N := (Real.sqrt_le_left hnp.le).mpr (by nlinarith)
  have hcoeff : 10 * √5 * focusKernelConstant A / (N : ℝ) ≤
      10 * √5 * focusKernelConstant A / √(N : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrt
  refine (focusDensityField_bound hN hs hX p).trans ?_
  refine (add_le_add (mul_le_mul hcoeff hfull (norm_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_left hmeans (by positivity))).trans ?_
  unfold focusResponseConstant
  exact le_of_eq (by ring)

/-- The small term remaining after keeping the incident wave. -/
def focusArrayError (M A B : ℝ) (N : ℕ) : ℝ :=
  focusTail M (focusAngularConstant A)
    (focusScatteringConstant A (‖focusGamma‖ / 8) (2 * √(2 * B ^ 2 + 2 * (3 * M) ^ 2)) B) N

theorem focusArrayError_tendsto (M A B : ℝ) :
    Tendsto (focusArrayError M A B) atTop (𝓝 0) :=
  focusTail_tendsto_zero _ _ _

theorem focus_product_uniform {N : ℕ} {M A B : ℝ}
    (hM : 0 < M) (hB : 0 ≤ B) (hN : 2 ≤ N) (hs : FocusSeparation M A N)
    (p : Densities N)
    (hp : √((∑ j, ‖p j - focusCircleLead M j‖ ^ 2) / (N : ℝ)) ≤
      B * (N : ℝ) ^ (-(2 / 3 : ℝ))) (X : ℂ) (hX : ‖X‖ ≤ A) :
    ‖focusFree M N (planeWave 1 1 X) (focusDensityField M p X) - besselV0 X‖ ≤
      2 / √(2 / π) / M + focusArrayError M A B N := by
  have hb := focusDensity_of_product_error hM hB (by omega : 0 < N) (fun i => p i) hp
  have hk := focusLayerSum_physical (by omega : 0 < N) hs hb hX
  rw [← dist_eq_norm]
  exact focusFree_pointwise hM hN hX hk

/-- Uniform convergence for a fixed amplitude is quantified before taking
the limit in M. The field need only be controlled on the chosen ball. -/
theorem eventually_focus_product_uniform {M B : ℝ} (A : ℝ)
    (hM : 0 < M) (hB : 0 ≤ B) (p : (N : ℕ) → Densities N)
    (hp : ∀ᶠ N : ℕ in atTop, √((∑ j, ‖p N j - focusCircleLead M j‖ ^ 2) / (N : ℝ)) ≤
      B * (N : ℝ) ^ (-(2 / 3 : ℝ))) :
    ∀ᶠ N : ℕ in atTop, ∀ X : ℂ, ‖X‖ ≤ A →
      ‖focusFree M N (planeWave 1 1 X) (focusDensityField M (p N) X) - besselV0 X‖ ≤
        2 / √(2 / π) / M + focusArrayError M A B N := by
  filter_upwards [eventually_ge_atTop 2, eventually_focusSeparation hM A, hp] with N hN hs hd
  exact focus_product_uniform hM hB hN hs (p N) hd

/-- Conversion from the two inverse estimates on the array to uniform
transfer over every point of the observation ball. -/
theorem eventually_focus_response_bound {M A : ℝ} (hM : 0 < M) (hA : 0 ≤ A)
    (P : (N : ℕ) → Traces N →L[ℂ] Densities N)
    (hp : ∃ U V : ℝ, 0 ≤ U ∧ 0 ≤ V ∧ ∀ᶠ N : ℕ in atTop, ∀ y : Traces N,
      ‖P N y‖ ≤ U * ‖y‖ ∧ √(∑ j, ‖(P N y j).1‖ ^ 2) ≤ V / √(N : ℝ) * ‖y‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ (y : Traces N) (X : ℂ), ‖X‖ ≤ A →
      ‖focusDensityField M (P N y) X‖ ≤ C / √(N : ℝ) * ‖y‖ := by
  obtain ⟨U, V, hU, hV, hv⟩ := hp
  refine ⟨focusResponseConstant A U V, focusResponseConstant_nonneg hA hU hV, ?_⟩
  filter_upwards [eventually_gt_atTop 0, eventually_focusSeparation hM A, hv] with N hN hs ht
  intro y X hX
  exact focus_response_bound hN hs hX y (P N y) (ht y).1 (ht y).2

/-- Pointwise integrability, in particular at each point of the whole
observation disk used for the evaluation maps. -/
theorem focus_circle_integrable {M A : ℝ} {N : ℕ} {X : ℂ}
    (hs : FocusSeparation M A N) (hX : ‖X‖ ≤ A) (p : CircleSelf.Density) (j : Fin N) :
    Integrable (fun t => CircleSelf.density p t * focusDiskKernel physicalH0 M j X t)
      logCircleMeasure := by
  have hc := focus_physical_continuous hs hX j
  have hK : ∀ᵐ t ∂logCircleMeasure, ‖focusDiskKernel physicalH0 M j X t‖ ≤
      focusKernelConstant A / (ringRadius N * √(ringRadius N)) + ‖focusLeadingKernel j X‖ :=
    Eventually.of_forall fun t => (norm_le_norm_sub_add _ (focusLeadingKernel j X)).trans
      (add_le_add_left (focus_physical_error hs hX j t) _)
  exact ((CircleSelf.density_memLp p).integrable (by norm_num)).mul_bdd hc.aestronglyMeasurable hK

theorem focusDensityField_add {M A : ℝ} {N : ℕ} {X : ℂ}
    (hs : FocusSeparation M A N) (hX : ‖X‖ ≤ A) (p q : Densities N) :
    focusDensityField M (p + q) X = focusDensityField M p X + focusDensityField M q X := by
  unfold focusDensityField focusLayerSum
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  change (∫ t, CircleSelf.density (p j + q j) t * focusDiskKernel physicalH0 M j X t
    ∂logCircleMeasure) =
    (∫ t, CircleSelf.density (p j) t * focusDiskKernel physicalH0 M j X t ∂logCircleMeasure) +
      ∫ t, CircleSelf.density (q j) t * focusDiskKernel physicalH0 M j X t ∂logCircleMeasure
  rw [← integral_add (focus_circle_integrable hs hX (p j) j)
    (focus_circle_integrable hs hX (q j) j)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add (p j).2.val (q j).2.val] with t ht
  have he : CircleSelf.density (p j + q j) t =
      CircleSelf.density (p j) t + CircleSelf.density (q j) t := by
    change (p j).1 + (q j).1 + ((p j).2.val + (q j).2.val) t =
      ((p j).1 + (p j).2.val t) + ((q j).1 + (q j).2.val t)
    rw [ht, Pi.add_apply]
    abel
  rw [he, add_mul]

theorem focusDensityField_smul (M : ℝ) {N : ℕ} (X : ℂ) (c : ℂ) (p : Densities N) :
    focusDensityField M (c • p) X = c • focusDensityField M p X := by
  unfold focusDensityField focusLayerSum
  rw [smul_eq_mul, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  unfold layerField
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c (p j).2.val] with t ht
  have he : CircleSelf.density ((c • p) j) t = c * CircleSelf.density (p j) t := by
    change c * (p j).1 + (c • (p j).2.val) t = c * ((p j).1 + (p j).2.val t)
    rw [ht, Pi.smul_apply, smul_eq_mul, mul_add]
  rw [he, mul_assoc]

/-- Complex linearity is proved from the actual Haar integrals, taking
account of the a.e. representatives of the zero-mean components. -/
def focusDensityEval {M A : ℝ} {N : ℕ} {X : ℂ}
    (hs : FocusSeparation M A N) (hX : ‖X‖ ≤ A) : Densities N →ₗ[ℂ] ℂ where
  toFun p := focusDensityField M p X
  map_add' := focusDensityField_add hs hX
  map_smul' := focusDensityField_smul M X

/-- A continuous linear evaluation map in trace coordinates. -/
def focusTraceEval {M A : ℝ} {N : ℕ} {X : ℂ} {C : ℝ}
    (hs : FocusSeparation M A N) (hX : ‖X‖ ≤ A) (P : Traces N →L[ℂ] Densities N)
    (h : ∀ y, ‖focusDensityField M (P y) X‖ ≤ C * ‖y‖) : Traces N →L[ℂ] ℂ :=
  ((focusDensityEval hs hX).comp P.toLinearMap).mkContinuous C h

@[simp] theorem focusTraceEval_apply {M A : ℝ} {N : ℕ} {X : ℂ} {C : ℝ}
    (hs : FocusSeparation M A N) (hX : ‖X‖ ≤ A) (P : Traces N →L[ℂ] Densities N)
    (h : ∀ y, ‖focusDensityField M (P y) X‖ ≤ C * ‖y‖) (y : Traces N) :
    focusTraceEval hs hX P h y = focusDensityField M (P y) X := rfl

end FPW
