import FPW.FluxEnergy
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Removal of the zero-set cutoff in the imaginary energy identity

At a zero of the continuous field the energy is assigned the value zero.
This choice does not require a derivative of the field at the boundary.
At every other point the truncation and its derivative eventually equal
one and zero, respectively.
-/

noncomputable section

namespace FPW.Flow

open MeasureTheory Filter Set Topology
open scoped ENNReal

/-- Fatou for a nonnegative sequence that stabilizes pointwise. In particular
no global measurability of an untruncated derivative is needed. -/
private theorem integrable_of_stabilizing_energy {F : ℕ → ℂ → ℝ} {G : ℂ → ℝ} {B : ℝ}
    (hnn : ∀ n x, 0 ≤ F n x) (hi : ∀ n, Integrable (F n))
    (hb : ∀ n, (∫ x : ℂ, F n x) ≤ B)
    (he : ∀ x, ∀ᶠ n in atTop, F n x = G x) :
    Integrable G := by
  have ht (x : ℂ) : Tendsto (fun n => F n x) atTop (𝓝 (G x)) :=
    tendsto_const_nhds.congr' ((he x).mono (fun _ h => h.symm))
  have hm := aestronglyMeasurable_of_tendsto_ae atTop
    (f := F) (g := G) (fun n => (hi n).aestronglyMeasurable) (Eventually.of_forall ht)
  have hnorm (x : ℂ) : liminf (fun n => ‖F n x‖ₑ) atTop = ‖G x‖ₑ :=
    (ht x).enorm.liminf_eq
  have hle : ∀ n, (∫⁻ x : ℂ, ‖F n x‖ₑ) ≤ ENNReal.ofReal B := by
    intro n
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hi n)]
    simp only [Real.norm_of_nonneg (hnn n _)]
    exact ENNReal.ofReal_le_ofReal (hb n)
  refine ⟨hm, ?_⟩
  unfold HasFiniteIntegral
  calc
    (∫⁻ x : ℂ, ‖G x‖ₑ) = ∫⁻ x : ℂ, liminf (fun n => ‖F n x‖ₑ) atTop := by
      simp only [hnorm]
    _ ≤ liminf (fun n => ∫⁻ x : ℂ, ‖F n x‖ₑ) atTop :=
      lintegral_liminf_le' (f := fun n x => ‖F n x‖ₑ) (u := atTop)
        (fun n => (hi n).aestronglyMeasurable.enorm)
    _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal B) atTop :=
      liminf_le_liminf (Eventually.of_forall hle)
    _ < ∞ := by rw [liminf_const]; exact ENNReal.ofReal_lt_top

/-- Zero integrals of the full imaginary identity pass to its pointwise
limit by a single application of dominated convergence. -/
private theorem integral_zero_of_stabilizing {F : ℕ → ℂ → ℝ} {G E : ℂ → ℝ}
    (hm : ∀ n, AEStronglyMeasurable (F n) volume)
    (hg : Integrable G) (he : Integrable E)
    (hbound : ∀ n x, ‖F n x‖ ≤ |G x| + 8 * E x)
    (hlim : ∀ x, ∀ᶠ n in atTop, F n x = G x)
    (hz : ∀ n, (∫ x : ℂ, F n x) = 0) :
    (∫ x : ℂ, G x) = 0 := by
  have ht (x : ℂ) : Tendsto (fun n => F n x) atTop (𝓝 (G x)) :=
    tendsto_const_nhds.congr' ((hlim x).mono (fun _ h => h.symm))
  have hl := tendsto_integral_of_dominated_convergence (F := F) (f := G)
    (fun x => |G x| + 8 * E x) hm (hg.abs.add (he.const_mul 8))
    (fun n => Eventually.of_forall (hbound n)) (Eventually.of_forall ht)
  simp only [hz] at hl
  exact tendsto_nhds_unique hl tendsto_const_nhds

variable {Ω : Set ℂ} {k : ℝ} {u : Field} {φ : ℂ → ℝ}

/-- The energy used for domination. It is assigned zero on the full nodal
set, which can include the complement of the open physical region. -/
def liveEnergy (u : Field) (φ : ℂ → ℝ) : ℂ → ℝ :=
  {x | u x ≠ 0}.indicator (fun x => φ x * cost u x)

theorem liveEnergy_off {x : ℂ} (hx : u x = 0) : liveEnergy u φ x = 0 :=
  indicator_of_notMem (show x ∉ {x | u x ≠ 0} from fun h => h hx) _

theorem liveEnergy_on {x : ℂ} (hx : u x ≠ 0) :
    liveEnergy u φ x = φ x * cost u x :=
  indicator_of_mem (show x ∈ {x | u x ≠ 0} from hx) _

theorem liveEnergy_nonneg (hp : ∀ x, 0 ≤ φ x) (x : ℂ) : 0 ≤ liveEnergy u φ x := by
  by_cases hx : u x = 0
  · rw [liveEnergy_off hx]
  · rw [liveEnergy_on hx]
    exact mul_nonneg (hp x) (cost_nonneg u x)

private theorem eventual_energy (u : Field) (φ : ℂ → ℝ) (x : ℂ) :
    ∀ᶠ n : ℕ in atTop, φ x * cut n (‖u x‖ ^ 2) * cost u x = liveEnergy u φ x := by
  by_cases hx : u x = 0
  · refine Eventually.of_forall fun n => ?_
    rw [liveEnergy_off hx, hx, norm_zero, zero_pow (by decide : 2 ≠ (0 : ℕ)),
      cut_zero n (by positivity), mul_zero, zero_mul]
  · filter_upwards [eventually_cut_one (pow_pos (norm_pos_iff.mpr hx) 2)] with n hn
    rw [hn, mul_one, liveEnergy_on hx]

private theorem liveEnergy_of_bound (hp : ∀ x, 0 ≤ φ x)
    (hb : ∃ C : ℝ, ∀ n : ℕ,
      Integrable (fun x => φ x * cut n (‖u x‖ ^ 2) * cost u x) ∧
      (∫ x : ℂ, φ x * cut n (‖u x‖ ^ 2) * cost u x) ≤ C) :
    Integrable (liveEnergy u φ) := by
  obtain ⟨C, hC⟩ := hb
  exact integrable_of_stabilizing_energy
    (F := fun n x => φ x * cut n (‖u x‖ ^ 2) * cost u x) (B := C)
    (fun n x => mul_nonneg (mul_nonneg (hp x) (cut_nonneg n _)) (cost_nonneg u x))
    (fun n => (hC n).1) (fun n => (hC n).2) (eventual_energy u φ)

private theorem cutoff_pair_bound (u : Field) (φ : ℂ → ℝ) (n : ℕ) (x : ℂ) :
    ‖cut n (‖u x‖ ^ 2) * (pair u φ x).im‖ ≤ |(pair u φ x).im| := by
  rw [norm_mul, Real.norm_of_nonneg (cut_nonneg _ _), Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (cut_le_one _ _)

private theorem eventual_pair (u : Field) (φ : ℂ → ℝ) (x : ℂ) :
    ∀ᶠ n : ℕ in atTop, cut n (‖u x‖ ^ 2) * (pair u φ x).im = (pair u φ x).im := by
  by_cases hx : u x = 0
  · exact Eventually.of_forall fun n => by simp [pair, hx]
  · filter_upwards [eventually_cut_one (pow_pos (norm_pos_iff.mpr hx) 2)] with n hn
    rw [hn, one_mul]

private theorem eventual_null_derivative (u : Field) (x : ℂ) :
    ∀ᶠ n : ℕ in atTop, ‖u x‖ ^ 2 * cutD n (‖u x‖ ^ 2) = 0 := by
  by_cases hx : u x = 0
  · exact Eventually.of_forall fun n => by simp [hx]
  · filter_upwards [eventually_cutD_zero (pow_pos (norm_pos_iff.mpr hx) 2)] with n hn
    rw [hn, mul_zero]

private theorem cutoff_source_bound {n : ℕ} {x : ℂ} {z : ℂ}
    (hz : ‖z‖ ≤ 8 * φ x * cost u x)
    (h0 : ‖u x‖ ^ 2 * cutD n (‖u x‖ ^ 2) = 0 → z = 0) :
    ‖z.im‖ ≤ 8 * liveEnergy u φ x := by
  by_cases hx : u x = 0
  · rw [liveEnergy_off hx, h0 (by simp [hx]), Complex.zero_im, norm_zero, mul_zero]
  · rw [Real.norm_eq_abs, liveEnergy_on hx, ← mul_assoc]
    exact (Complex.abs_im_le_norm z).trans hz

/-- The flux density is integrable using only the support condition on the
gradient of the test function. -/
theorem flux_pair_integrable (hΩ : IsOpen Ω) (hu : Continuous u)
    (hd : Helmholtz k u Ω) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hs : tsupport (fderiv ℝ φ) ⊆ Ω) :
    Integrable (fun x => (pair u φ x).im) :=
  (pair_integrable hΩ hu hd hφ hc hs).im

variable (hΩ : IsOpen Ω) (hu : Continuous u) (hz : ∀ x ∉ Ω, u x = 0)
  (hd : Helmholtz k u Ω) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
  (hs : tsupport (fderiv ℝ φ) ⊆ Ω) (hp : ∀ x, 0 ≤ φ x)

include hΩ hu hz hd hφ hc hs hp

/-- Fatou removes the energy cutoff on the nonzero set. -/
theorem liveEnergy_integrable : Integrable (liveEnergy u φ) :=
  liveEnergy_of_bound hp (energy_bound hΩ hu hz hd hφ hc hs hp)

theorem energy_integrable :
    IntegrableOn (fun x => φ x * cost u x) {x | u x ≠ 0} := by
  have hm : MeasurableSet {x | u x ≠ 0} := (isOpen_ne_fun hu continuous_const).measurableSet
  exact (integrable_indicator_iff hm).mp (liveEnergy_integrable hΩ hu hz hd hφ hc hs hp)

/-- Removal of the cutoff in the full imaginary identity. The error term
vanishes at every zero, so the proof uses only the energy of the nonzero set. -/
theorem flux_zero : (∫ x : ℂ, (pair u φ x).im) = 0 := by
  refine integral_zero_of_stabilizing
    (F := fun n x => cut n (‖u x‖ ^ 2) * (pair u φ x).im + (extra u φ n x).im)
    (fun n => (flux_imag_integrable hΩ hu hz hd hφ hc hs hp n).aestronglyMeasurable)
    (flux_pair_integrable hΩ hu hd hφ hc hs) (liveEnergy_integrable hΩ hu hz hd hφ hc hs hp)
    ?_ ?_ (flux_imag_cut hΩ hu hz hd hφ hc hs hp)
  · intro n x
    exact (norm_add_le _ _).trans (add_le_add (cutoff_pair_bound u φ n x)
      (cutoff_source_bound (n := n) (extra_bound hΩ hu hz hd.1 hφ n x (hp x))
        (extra_zero hΩ hu hz hd.1 hφ n x)))
  · intro x
    filter_upwards [eventual_pair u φ x, eventual_null_derivative u x] with n h₁ h₂
    rw [h₁, extra_zero hΩ hu hz hd.1 hφ n x h₂, Complex.zero_im, add_zero]

end FPW.Flow

end
