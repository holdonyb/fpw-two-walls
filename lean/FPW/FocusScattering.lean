import FPW.FocusSums
import FPW.HankelRadiator
import FPW.RingPhysical
import FPW.CircleSelf

/-!
# From the density bounds to the focused scattered field

All angular integrals use probability Haar measure. The finite array uses
the root mean square over the disks. The input is the density estimate in
(9), before the far-field expansion of the exact single layers.
-/

noncomputable section

namespace FPW

open Finset MeasureTheory AddCircle Filter
open scoped Real ENNReal Topology

local instance : Fact (0 < (2 : ℝ) * π) := ⟨by positivity⟩

/-- Leading constant density at disk j for the unit incident wave. -/
def focusLeadingDensity (M : ℝ) {N : ℕ} (j : Fin N) : ℂ :=
  -Complex.I * M * (√(ringRadius N) : ℂ) * (ringWeight j : ℂ) *
    planeWave 1 1 (ringCenter j) / N

/-- The direction-dependent kernel at the center of each disk. -/
def focusLeadingKernel {N : ℕ} (j : Fin N) (X : ℂ) : ℂ :=
  focusGamma * oscExp (ringRadius N) * focusKernel j X / (√(ringRadius N) : ℂ)

/-- The actual single-layer sum, with no angular truncation. -/
def focusLayerSum (H : ℝ → ℂ) (M : ℝ) {N : ℕ}
    (ρ : Fin N → LogTheta → ℂ) (X : ℂ) : ℂ :=
  ∑ j, layerField logCircleMeasure (diskSource (ringCenter j) (microRadius M j)) (ρ j) H X

/-- The full density and its constant component are controlled separately.
The higher angular modes are kept inside the first norm. -/
structure FocusDensityBounds (M U B : ℝ) {N : ℕ} (ρ : Fin N → LogTheta → ℂ) : Prop where
  mem : ∀ j, MemLp (ρ j) 2 logCircleMeasure
  size : √((∑ j, ‖(mem j).toLp (ρ j)‖ ^ 2) / (N : ℝ)) ≤ U / √(N : ℝ)
  error : √((∑ j, ‖(∫ t, ρ j t ∂logCircleMeasure) - focusLeadingDensity M j‖ ^ 2) /
    (N : ℝ)) ≤ B * (N : ℝ) ^ (-(2 / 3 : ℝ))

theorem focusLeadingKernel_norm {N : ℕ} (j : Fin N) (X : ℂ) :
    ‖focusLeadingKernel j X‖ = ‖focusGamma‖ / √(ringRadius N) := by
  rw [focusLeadingKernel, norm_div, norm_mul, norm_mul, norm_oscExp, focusKernel,
    norm_planeWave, mul_one, mul_one, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]

theorem focus_leading_sum (M : ℝ) {N : ℕ} (hN : 0 < N) (X : ℂ) :
    (∑ j : Fin N, focusLeadingDensity M j * focusLeadingKernel j X) =
      focusLead M (fun j : Fin N => focusKernel j X) := by
  have hs : (√(ringRadius N) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (ringRadius_pos hN)).ne'
  simp only [focusLead, focusWeighted, focusMean, focusCoeff, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  unfold focusLeadingDensity focusLeadingKernel
  field_simp

/-- Cauchy-Schwarz in the normalized array norm. -/
theorem focus_sum_le_rms {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ) {K : ℝ}
    (ha : √((∑ j, a j ^ 2) / (N : ℝ)) ≤ K) :
    ∑ j, a j ≤ (N : ℝ) * K := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hp : 0 ≤ ∑ j, a j ^ 2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt univ (fun _ : Fin N => 1) a
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hcs
  refine hcs.trans ?_
  rw [Real.sqrt_div hp] at ha
  have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ (Real.sqrt_pos.mpr hN')).mp ha)
    (Real.sqrt_nonneg (N : ℝ))
  refine h.trans ?_
  exact le_of_eq (by rw [mul_left_comm, ← sq, Real.sq_sqrt hN'.le, mul_comm])

/-- The L¹ norm with probability measure is at most the L² norm. -/
theorem focus_circle_L1 {ρ : LogTheta → ℂ} (hρ : MemLp ρ 2 logCircleMeasure) :
    (∫ t, ‖ρ t‖ ∂logCircleMeasure) ≤ ‖hρ.toLp ρ‖ := by
  rw [Lp.norm_toLp, integral_norm_eq_lintegral_enorm hρ.aestronglyMeasurable,
    ← eLpNorm_one_eq_lintegral_enorm]
  exact ENNReal.toReal_mono hρ.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) hρ.aestronglyMeasurable)

/-- A uniform kernel error controls the entire layer, regardless of angular
coupling in the solved density. -/
theorem focus_circle_replacement {ρ K : LogTheta → ℂ} (hρ : MemLp ρ 2 logCircleMeasure)
    (hK : Continuous K) {z : ℂ} {E : ℝ} (hE : 0 ≤ E) (h : ∀ t, ‖K t - z‖ ≤ E) :
    ‖(∫ t, ρ t * K t ∂logCircleMeasure) -
      (∫ t, ρ t ∂logCircleMeasure) * z‖ ≤ ‖hρ.toLp ρ‖ * E := by
  have hi : Integrable ρ logCircleMeasure := hρ.integrable (by norm_num)
  have hbd : ∀ᵐ t ∂logCircleMeasure, ‖K t‖ ≤ E + ‖z‖ :=
    Eventually.of_forall (fun t => (norm_le_norm_sub_add (K t) z).trans
      (add_le_add_left (h t) _))
  have hi' := hi.mul_bdd hK.aestronglyMeasurable hbd
  rw [← integral_mul_const, ← integral_sub hi' (hi.mul_const z)]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ t, ‖ρ t‖ * E ∂logCircleMeasure := by
      refine integral_mono (hi'.sub (hi.mul_const z)).norm (hi.norm.mul_const E) ?_
      intro t
      simp only [← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_left (h t) (norm_nonneg _)
    _ ≤ _ := by
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (focus_circle_L1 hρ) hE

/-- Exact kernel at one microdisk, with source parameter t. -/
def focusDiskKernel (H : ℝ → ℂ) (M : ℝ) {N : ℕ} (j : Fin N) (X : ℂ) (t : LogTheta) : ℂ :=
  H ‖X - diskSource (ringCenter j) (microRadius M j) t‖

/-- Transfer both mean-square bounds to the center field for any uniform
pointwise estimate E on the disk kernels. -/
theorem focus_sum_replacement {N : ℕ} {M U B : ℝ} {ρ : Fin N → LogTheta → ℂ}
    (hN : 0 < N) (hρ : FocusDensityBounds M U B ρ)
    {H : ℝ → ℂ} {X : ℂ} {E : ℝ} (hE : 0 ≤ E)
    (hc : ∀ j : Fin N, Continuous (focusDiskKernel H M j X))
    (hk : ∀ (j : Fin N) (t : LogTheta),
      ‖focusDiskKernel H M j X t - focusLeadingKernel j X‖ ≤ E) :
    ‖focusLayerSum H M ρ X - focusLead M (fun j : Fin N => focusKernel j X)‖ ≤
      (N : ℝ) * (U / √(N : ℝ)) * E +
      (N : ℝ) * (B * (N : ℝ) ^ (-(2 / 3 : ℝ))) * (‖focusGamma‖ / √(ringRadius N)) := by
  let b (j : Fin N) := ∫ t, ρ j t ∂logCircleMeasure
  let W (j : Fin N) := ∫ t, ρ j t * focusDiskKernel H M j X t ∂logCircleMeasure
  let z (j : Fin N) := focusLeadingKernel j X
  have hsum : (∑ j, W j) - (∑ j, focusLeadingDensity M j * z j) =
      (∑ j, (W j - b j * z j)) + ∑ j, (b j - focusLeadingDensity M j) * z j := by
    simp only [sub_mul, sum_sub_distrib]
    ring
  have h₁ : ‖∑ j, (W j - b j * z j)‖ ≤ (N : ℝ) * (U / √(N : ℝ)) * E := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ j, ‖(hρ.mem j).toLp (ρ j)‖ * E :=
        sum_le_sum (fun j _ => focus_circle_replacement (hρ.mem j) (hc j) hE (hk j))
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right
          (focus_sum_le_rms hN (fun j => ‖(hρ.mem j).toLp (ρ j)‖) hρ.size) hE
  have h₂ : ‖∑ j, (b j - focusLeadingDensity M j) * z j‖ ≤
      (N : ℝ) * (B * (N : ℝ) ^ (-(2 / 3 : ℝ))) * (‖focusGamma‖ / √(ringRadius N)) := by
    refine (norm_sum_le _ _).trans ?_
    simp only [z, norm_mul, focusLeadingKernel_norm, ← sum_mul]
    exact mul_le_mul_of_nonneg_right
      (focus_sum_le_rms hN (fun j => ‖b j - focusLeadingDensity M j‖) hρ.error)
      (by positivity)
  rw [← focus_leading_sum M hN X]
  change ‖(∑ j, W j) - (∑ j, focusLeadingDensity M j * z j)‖ ≤ _
  rw [hsum]
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

/-- The two summands scale like `N⁻¹` and `N^(-1/6)` respectively. -/
theorem focus_sum_rates {N : ℕ} {U D : ℝ} (B : ℝ) (hN : 0 < N)
    (hU : 0 ≤ U) (hD : 0 ≤ D) :
    (N : ℝ) * (U / √(N : ℝ)) * (D / (ringRadius N * √(ringRadius N))) +
      (N : ℝ) * (B * (N : ℝ) ^ (-(2 / 3 : ℝ))) * (‖focusGamma‖ / √(ringRadius N)) ≤
      (5 * √5 * U * D + √5 * B * ‖focusGamma‖) * focusRate N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have he : (N : ℝ) * (U / √(N : ℝ)) * (D / (ringRadius N * √(ringRadius N))) =
      5 * √5 * U * D * (N : ℝ) ^ (-(1 : ℝ)) := by
    rw [ringRadius, Real.sqrt_div hN'.le, Real.rpow_neg_one]
    field_simp
    rw [Real.sq_sqrt hN'.le]
    ring
  have he' : (N : ℝ) * (B * (N : ℝ) ^ (-(2 / 3 : ℝ))) *
      (‖focusGamma‖ / √(ringRadius N)) = √5 * B * ‖focusGamma‖ * focusRate N := by
    have hp : (N : ℝ) * (N : ℝ) ^ (-(2 / 3 : ℝ)) / √(N : ℝ) = focusRate N := by
      rw [Real.sqrt_eq_rpow]
      rw [show (↑N:ℝ) * (N : ℝ) ^ (-(2 / 3 : ℝ)) =
        (N : ℝ) ^ (1 + -(2 / 3 : ℝ)) by rw [Real.rpow_add hN', Real.rpow_one]]
      rw [← Real.rpow_sub hN', focusRate, show (1 + -(2 / 3 : ℝ)) - 1 / 2 = -(1 / 6) by ring]
    rw [ringRadius, Real.sqrt_div hN'.le, ← hp]
    field_simp
  rw [he, he', add_mul]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hN : (1 : ℝ) ≤ N) (by norm_num : -(1 : ℝ) ≤ -(1 / 6))) (by positivity)) _

/-- A scale separation adequate for estimating the kernel all along each
disk boundary, including its nearest point to the observation ball. -/
structure FocusSeparation (M A : ℝ) (N : ℕ) : Prop where
  large : 2 * (A + 1 + 1 + 1) ≤ ringRadius N
  small : ∀ j : Fin N, microRadius M j ≤ 1 / ringRadius N

theorem eventually_focusSeparation {M : ℝ} (hM : 0 < M) (A : ℝ) :
    ∀ᶠ N : ℕ in atTop, FocusSeparation M A N := by
  let c := 5 * π / (6 * M)
  have hc : 0 < c := by unfold c; positivity
  have ht : Tendsto (fun n : ℕ => ringRadius n * microEnvelope M n) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 c hc).comp
      (Real.tendsto_sqrt_atTop.comp ringRadius_tendsto_atTop)
    simpa only [Function.comp_def, Real.rpow_two, Real.sq_sqrt (ringRadius_nonneg _),
      microEnvelope, c, neg_mul] using h
  filter_upwards [eventually_gt_atTop 0, ringRadius_tendsto_atTop.eventually
    (eventually_ge_atTop (2 * (A + 1 + 1 + 1))), ht.eventually_lt_const zero_lt_one] with n hn hr h
  refine ⟨hr, fun j => (microRadius_le_envelope hM j).trans ?_⟩
  rw [le_div_iff₀ (ringRadius_pos hn), mul_comm]
  exact h.le

private theorem focus_phase_eq (θ : ℝ) : layerPhase θ = oscExp θ := by
  rw [layerPhase, oscExp, mul_comm Complex.I]

private theorem focus_plane_eq (e X : ℂ) :
    planeWave 1 (-e) X = layerPhase (-((star e) * X).re) := by
  rw [planeWave, layerPhase, star_neg, neg_mul, Complex.neg_re, one_mul]

private theorem focus_ring_center_eq {N : ℕ} (j : Fin N) :
    ringCenter j = (ringRadius N : ℂ) * oscExp (ringAngle j) := by
  rw [ringCenter, oscExp, mul_comm Complex.I]

private theorem focus_shift_bound {N : ℕ} (M : ℝ) (j : Fin N) (t : LogTheta) :
    ‖(microRadius M j : ℂ) * fourier 1 t‖ = microRadius M j := by
  rw [norm_mul, Complex.norm_of_nonneg (microRadius_pos M j).le,
    show ‖fourier 1 t‖ = 1 from Circle.norm_coe _, mul_one]

private theorem focus_phase_shift {e X y : ℂ} (he : ‖e‖ = 1) :
    ‖layerPhase (-((star e) * (X - y)).re) - layerPhase (-((star e) * X).re)‖ ≤ ‖y‖ := by
  rw [focus_phase_eq, focus_phase_eq]
  refine (focus_osc_lipschitz _ _).trans ?_
  rw [mul_sub, Complex.sub_re, neg_sub_neg, sub_sub_cancel]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_star, he, one_mul]

private theorem focus_disk_dist {N : ℕ} (M : ℝ) (j : Fin N) (t : LogTheta) (X : ℂ) :
    ‖X - diskSource (ringCenter j) (microRadius M j) t‖ =
      ‖(ringRadius N : ℂ) * oscExp (ringAngle j) -
        (X - (microRadius M j : ℂ) * fourier 1 t)‖ := by
  rw [norm_sub_rev, diskSource, focus_ring_center_eq]
  congr 1
  ring

theorem focusDiskKernel_continuous {M A : ℝ} {N : ℕ} {X : ℂ}
    (hs : FocusSeparation M A N) (hX : ‖X‖ ≤ A) (j : Fin N)
    {H : ℝ → ℂ} (hc : ContinuousOn H (Set.Ioi 0)) :
    Continuous (focusDiskKernel H M j X) := by
  have hA := (norm_nonneg X).trans hX
  have hr := hs.large
  have hr' : 0 < ringRadius N := by linarith
  have hsmall : microRadius M j ≤ 1 := (hs.small j).trans ((div_le_one hr').mpr (by linarith))
  refine hc.comp_continuous (continuous_const.sub
    (diskSource_continuous (ringCenter j) (microRadius M j))).norm ?_
  intro t
  change 0 < ‖X - diskSource (ringCenter j) (microRadius M j) t‖
  rw [focus_disk_dist]
  refine lt_of_lt_of_le ?_ (norm_sub_norm_le _ _)
  rw [norm_mul, Complex.norm_of_nonneg hr'.le, norm_oscExp, mul_one]
  have hh := norm_sub_le X ((microRadius M j : ℂ) * fourier 1 t)
  rw [focus_shift_bound] at hh
  linarith

/-- Uniform coefficient in the O(r^(-3/2)) kernel error. -/
def focusDiskError (A C : ℝ) : ℝ :=
  4 * C + ‖focusGamma‖ * (2 * (A + 1) + (A + 1) ^ 2) + ‖focusGamma‖

theorem focusDiskError_nonneg {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) :
    0 ≤ focusDiskError A C := by
  unfold focusDiskError
  positivity

/-- Translate the radial expansion, keeping the whole boundary circle. -/
theorem focusDiskKernel_error {M A C : ℝ} {N : ℕ} {X : ℂ} {H : ℝ → ℂ}
    (hs : FocusSeparation M A N) (hX : ‖X‖ ≤ A)
    (hC : 0 < C) (hfar : ∀ t : ℝ, 1 ≤ t →
      ‖H t - focusGamma * layerPhase t / (√t : ℂ)‖ ≤ C / (t * √t))
    (j : Fin N) (t : LogTheta) :
    ‖focusDiskKernel H M j X t - focusLeadingKernel j X‖ ≤
      focusDiskError A C / (ringRadius N * √(ringRadius N)) := by
  let r := ringRadius N
  let e := oscExp (ringAngle j)
  let y := (microRadius M j : ℂ) * fourier 1 t
  let w := X - y
  let z := (√r : ℂ) * layerPhase (-r)
  have hA := (norm_nonneg X).trans hX
  have hr : 2 * (A + 1 + 1 + 1) ≤ r := hs.large
  have hr' : 0 < r := by linarith
  have he : ‖e‖ = 1 := norm_oscExp _
  have hy : ‖y‖ ≤ 1 / r := (focus_shift_bound M j t).le.trans (hs.small j)
  have hw : ‖w‖ ≤ A + 1 := (norm_sub_le _ _).trans
    (add_le_add hX (hy.trans ((div_le_one hr').mpr (by linarith))))
  have h₁ := layer_point_far (by positivity : 0 < A + 1) zero_lt_one hC hr he hw hfar
  have h₂ : ‖focusGamma * layerPhase (-((star e) * w).re) -
      focusGamma * layerPhase (-((star e) * X).re)‖ ≤ ‖focusGamma‖ * (1 / r) := by
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left ((focus_phase_shift he).trans hy) (norm_nonneg _)
  have hz : ‖z‖ = √r := by
    rw [show z = (√r : ℂ) * layerPhase (-r) from rfl, norm_mul, focus_phase_eq, norm_oscExp,
      mul_one, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hmain : z * focusLeadingKernel j X = focusGamma * layerPhase (-((star e) * X).re) := by
    have hexp : layerPhase (-r) * oscExp r = 1 := by
      rw [focus_phase_eq, ← oscExp_add, neg_add_cancel]
      simp [oscExp]
    have hne := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr').ne'
    change (√r : ℂ) * layerPhase (-r) *
      (focusGamma * oscExp r * planeWave 1 (-e) X / (√r : ℂ)) = _
    rw [focus_plane_eq]
    calc
      _ = layerPhase (-r) * oscExp r * (focusGamma * layerPhase (-((star e) * X).re)) := by
        field_simp
      _ = _ := by rw [hexp, one_mul]
  rw [focusDiskKernel, focus_disk_dist]
  change ‖H ‖(r : ℂ) * e - w‖ - focusLeadingKernel j X‖ ≤ focusDiskError A C / (r * √r)
  rw [← div_div, le_div_iff₀ (Real.sqrt_pos.mpr hr'), mul_comm, ← hz, ← norm_mul, mul_sub, hmain]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (focusGamma * layerPhase (-((star e) * w).re)) _).trans ?_
  refine (add_le_add h₁ h₂).trans ?_
  unfold focusDiskError
  exact le_of_eq (by ring)

/-- Explicit coefficient for the N^(-1/6) error in (10). -/
def focusScatteringConstant (A C U B : ℝ) : ℝ :=
  5 * √5 * U * focusDiskError A C + √5 * B * ‖focusGamma‖

theorem focusLayerSum_bound {N : ℕ} {M A C U B : ℝ} {ρ : Fin N → LogTheta → ℂ}
    (hN : 0 < N) (hs : FocusSeparation M A N) (hρ : FocusDensityBounds M U B ρ)
    {H : ℝ → ℂ} (hc : ContinuousOn H (Set.Ioi 0))
    (hC : 0 < C) (hfar : ∀ t : ℝ, 1 ≤ t →
      ‖H t - focusGamma * layerPhase t / (√t : ℂ)‖ ≤ C / (t * √t))
    {X : ℂ} (hX : ‖X‖ ≤ A) :
    ‖focusLayerSum H M ρ X - focusLead M (fun j : Fin N => focusKernel j X)‖ ≤
      focusScatteringConstant A C U B * focusRate N := by
  have hd := focusDiskError_nonneg ((norm_nonneg X).trans hX) hC.le
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hu : 0 ≤ U := by
    have hp := (Real.sqrt_nonneg _).trans hρ.size
    have h := (le_div_iff₀ (by positivity : 0 < √(N : ℝ))).mp hp
    simpa only [zero_mul] using h
  have hr := ringRadius_pos hN
  exact (focus_sum_replacement hN hρ
    (by positivity : 0 ≤ focusDiskError A C / (ringRadius N * √(ringRadius N)))
    (fun j => focusDiskKernel_continuous hs hX j hc)
    (focusDiskKernel_error hs hX hC hfar)).trans (focus_sum_rates B hN hu hd)


/-- The physical response has the same leading coefficient and phase as
the normalized incident-field calculation. -/
theorem focusLayerSum_physical {N : ℕ} {M A U B : ℝ} {ρ : Fin N → LogTheta → ℂ}
    (hN : 0 < N) (hs : FocusSeparation M A N) (hρ : FocusDensityBounds M U B ρ)
    {X : ℂ} (hX : ‖X‖ ≤ A) :
    ‖focusLayerSum physicalH0 M ρ X - focusLead M (fun j : Fin N => focusKernel j X)‖ ≤
      focusScatteringConstant A (‖focusGamma‖ / 8) U B * focusRate N := by
  have hpos : 0 < ‖focusGamma‖ / 8 := by rw [norm_focusGamma]; positivity
  refine focusLayerSum_bound hN hs hρ ?_ hpos ?_ hX
  · exact fun _ ht => (hasDerivAt_physicalH0 ht).continuousAt.continuousWithinAt
  · intro t ht
    have h := physicalH0_far (zero_lt_one.trans_le ht)
    rw [physicalGamma_eq_focusGamma] at h
    rw [focus_phase_eq, div_div, ← mul_assoc]
    exact h

/-- PI525 (10) supplies the remaining field in the three-mode estimate. -/
theorem focusBounds_of_density {N : ℕ} {M A U B : ℝ} {ρ : Fin N → LogTheta → ℂ}
    (hN : 2 ≤ N) (hs : FocusSeparation M A N) (hρ : FocusDensityBounds M U B ρ)
    {X : ℂ} (hX : ‖X‖ ≤ A) :
    FocusBounds M (focusAngularConstant A) (focusScatteringConstant A (‖focusGamma‖ / 8) U B)
      (fun j : Fin N => focusKernel j X) (focusLayerSum physicalH0 M ρ X) (besselV0 X) :=
  focusBounds_of_scattering hN hX (focusLayerSum_physical (by omega) hs hρ hX)

/-- The actual normalized field, retaining its original plane-wave term. -/
def focusPhysicalFree (M : ℝ) {N : ℕ} (ρ : Fin N → LogTheta → ℂ) (X : ℂ) : ℂ :=
  focusFree M N (planeWave 1 1 X) (focusLayerSum physicalH0 M ρ X)

/-- The ball norm estimate with no assumed far-field or quadrature bound. -/
theorem focusPhysicalFree_L2 {N : ℕ} {M A U B : ℝ} {ρ : Fin N → LogTheta → ℂ}
    (hM : 0 < M) (hN : 2 ≤ N) (hs : FocusSeparation M A N)
    (hρ : FocusDensityBounds M U B ρ) :
    eLpNorm (fun X => focusPhysicalFree M ρ X - besselV0 X) 2 (focusBallMeasure A) ≤
      focusL2Bound A (2 / √(2 / π) / M + focusTail M (focusAngularConstant A)
        (focusScatteringConstant A (‖focusGamma‖ / 8) U B) N) :=
  focusFree_L2 (k := focusLayerSum physicalH0 M ρ) hM hN
    (fun _ hx => focusLayerSum_physical (by omega) hs hρ hx)

/-- The choice order for physical radii. Constants in (9) may grow with M. -/
theorem eventually_focusPhysicalFree_L2_lt {A ε : ℝ} (hA : 0 ≤ A) (hε : 0 < ε)
    {U B : ℕ → ℝ} {ρ : ℕ → (N : ℕ) → Fin N → LogTheta → ℂ}
    (hρ : ∀ᶠ M : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      FocusDensityBounds M (U M) (B M) (ρ M N)) :
    ∀ᶠ M : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      eLpNorm (fun X => focusPhysicalFree M (ρ M N) X - besselV0 X) 2
        (focusBallMeasure A) < ENNReal.ofReal ε := by
  refine eventually_focusFree_L2_lt hA hε
    (C := fun M => focusScatteringConstant A (‖focusGamma‖ / 8) (U M) (B M))
    (k := fun M N => focusLayerSum physicalH0 M (ρ M N)) ?_
  filter_upwards [eventually_gt_atTop 0, hρ] with M hM hb
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  filter_upwards [eventually_gt_atTop 0, eventually_focusSeparation hm A, hb] with N hN hs hd
  exact fun _ hx => focusLayerSum_physical hN hs hd hx

/-- Pass from the mean/product Banach coordinates of the self-layer
inverse to the genuine angular densities. -/
theorem focusDensity_of_circle {N : ℕ} {M U B : ℝ} (p : Fin N → CircleSelf.Density)
    (hs : √((∑ j, ‖p j‖ ^ 2) / (N : ℝ)) ≤ U / √(N : ℝ))
    (hb : √((∑ j, ‖(p j).1 - focusLeadingDensity M j‖ ^ 2) / (N : ℝ)) ≤
      B * (N : ℝ) ^ (-(2 / 3 : ℝ))) :
    FocusDensityBounds M (2 * U) B (fun j => CircleSelf.density (p j)) := by
  refine ⟨fun j => CircleSelf.density_memLp (p j), ?_, ?_⟩
  · have hsum : (∑ j, ‖(CircleSelf.density_memLp (p j)).toLp
        (CircleSelf.density (p j))‖ ^ 2) ≤ 4 * ∑ j, ‖p j‖ ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      refine (pow_le_pow_left₀ (norm_nonneg _) (CircleSelf.density_norm_le (p j)) 2).trans ?_
      exact le_of_eq (by ring)
    refine (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hsum
      (by positivity : (0 : ℝ) ≤ N))).trans ?_
    rw [mul_div_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hs (by norm_num)
  · simpa only [CircleSelf.density_mean] using hb

/-- The ideal mean-only density in product coordinates. -/
def focusCircleLead (M : ℝ) {N : ℕ} (j : Fin N) : CircleSelf.Density :=
  (focusLeadingDensity M j, 0)

theorem focusCircleLead_norm {M : ℝ} (hM : 0 < M) {N : ℕ} (j : Fin N) :
    ‖focusCircleLead M j‖ ≤ 3 * M / √(N : ℝ) := by
  have hN := Nat.zero_lt_of_lt j.isLt
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hw := ringWeight_bounds j
  have hr : √(ringRadius N) ≤ √(N : ℝ) := Real.sqrt_le_sqrt
    (by unfold ringRadius; linarith)
  rw [focusCircleLead, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
  rw [focusLeadingDensity, norm_div, norm_mul, norm_planeWave, mul_one, norm_mul, norm_mul,
    norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_of_nonneg hM.le,
    Complex.norm_of_nonneg (Real.sqrt_nonneg _),
    Complex.norm_of_nonneg (zero_le_one.trans hw.1), Complex.norm_natCast]
  calc
    _ ≤ M * √(N : ℝ) * 3 / N := div_le_div_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hr hM.le) hw.2
        (zero_le_one.trans hw.1) (by positivity)) hN'.le
    _ = _ := by
      rw [div_eq_div_iff (by positivity) (by positivity)]
      have hx := Real.sq_sqrt hN'.le
      calc
        _ = 3 * M * √(N : ℝ) ^ 2 := by ring
        _ = _ := by rw [hx]

/-- A bound on the entire error in the product norm already controls
both data needed in (9). No separate mode-by-mode estimate is required. -/
theorem focusDensity_of_product_error {M B : ℝ} (hM : 0 < M) (hB : 0 ≤ B)
    {N : ℕ} (hN : 0 < N) (p : Fin N → CircleSelf.Density)
    (he : √((∑ j, ‖p j - focusCircleLead M j‖ ^ 2) / (N : ℝ)) ≤
      B * (N : ℝ) ^ (-(2 / 3 : ℝ))) :
    FocusDensityBounds M (2 * √(2 * B ^ 2 + 2 * (3 * M) ^ 2)) B
      (fun j => CircleSelf.density (p j)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  let e (j : Fin N) := ‖p j - focusCircleLead M j‖
  refine focusDensity_of_circle p ?_ ?_
  · have her : (∑ j, e j ^ 2) / (N : ℝ) ≤ (B / √(N : ℝ)) ^ 2 := by
      have he' : √((∑ j, e j ^ 2) / (N : ℝ)) ≤ B / √(N : ℝ) := by
        refine he.trans ?_
        rw [Real.sqrt_eq_rpow, div_eq_mul_inv B, ← Real.rpow_neg hN'.le]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num)) hB
      exact (Real.sqrt_le_left (by positivity)).mp he'
    have hsum : (∑ j, ‖p j‖ ^ 2) ≤ 2 * ∑ j, e j ^ 2 +
        (N : ℝ) * (2 * (3 * M / √(N : ℝ)) ^ 2) := by
      have hc : ∑ _j : Fin N, 2 * (3 * M / √(N : ℝ)) ^ 2 =
          (N : ℝ) * (2 * (3 * M / √(N : ℝ)) ^ 2) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← hc, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      have hpt : ‖p j‖ ≤ e j + 3 * M / √(N : ℝ) :=
        (norm_le_norm_sub_add _ (focusCircleLead M j)).trans
          (add_le_add_right (focusCircleLead_norm hM j) _)
      refine (pow_le_pow_left₀ (norm_nonneg _) hpt 2).trans ?_
      nlinarith [sq_nonneg (e j - 3 * M / √(N : ℝ))]
    refine (Real.sqrt_le_left (by positivity)).mpr ?_
    refine (div_le_div_of_nonneg_right hsum hN'.le).trans ?_
    rw [add_div, mul_div_assoc, mul_div_cancel_left₀ _ hN'.ne', div_pow, div_pow,
      Real.sq_sqrt (by positivity : 0 ≤ 2 * B ^ 2 + 2 * (3 * M) ^ 2)]
    refine (add_le_add_left (mul_le_mul_of_nonneg_left her (by norm_num : (0 : ℝ) ≤ 2))
      _).trans ?_
    exact le_of_eq (by rw [div_pow]; ring)
  · refine le_trans ?_ he
    refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ hN'.le)
    refine sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [Prod.norm_def]
    exact le_max_left _ _

/-- A product-space estimate for the solved array suffices to obtain
the normalized physical background in the ball, for arbitrary tolerance. -/
theorem eventually_focusPhysicalFree_of_product_error {A ε : ℝ}
    (hA : 0 ≤ A) (hε : 0 < ε) {B : ℕ → ℝ}
    {p : ℕ → (N : ℕ) → Fin N → CircleSelf.Density}
    (hB : ∀ᶠ M : ℕ in atTop, 0 ≤ B M)
    (hp : ∀ᶠ M : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      √((∑ j, ‖p M N j - focusCircleLead M j‖ ^ 2) / (N : ℝ)) ≤
        B M * (N : ℝ) ^ (-(2 / 3 : ℝ))) :
    ∀ᶠ M : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      eLpNorm (fun X => focusPhysicalFree M (fun j => CircleSelf.density (p M N j)) X -
        besselV0 X) 2 (focusBallMeasure A) < ENNReal.ofReal ε := by
  refine eventually_focusPhysicalFree_L2_lt hA hε (B := B)
    (U := fun M => 2 * √(2 * B M ^ 2 + 2 * (3 * (M : ℝ)) ^ 2))
    (ρ := fun M N j => CircleSelf.density (p M N j)) ?_
  filter_upwards [eventually_gt_atTop 0, hB, hp] with M hM hc he
  filter_upwards [eventually_gt_atTop 0, he] with N hN hd
  exact focusDensity_of_product_error (by exact_mod_cast hM) hc hN (p M N) hd

end FPW
