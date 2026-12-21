import FPW.Nicholson
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Exact mass, integrability and endpoint estimates for the scaled K₀ kernel. -/
namespace FPW.Nicholson

open Real Set MeasureTheory Filter
open scoped Topology

noncomputable def kernel (z : ℝ) : ℝ := macdonaldMoment 0 (2*z)
noncomputable def kernelD (z : ℝ) : ℝ := -2 * macdonaldMoment 1 (2*z)

private theorem sech_half_deriv (u : ℝ) :
    HasDerivAt (fun v => -arctan (exp (-v))) ((2 * cosh u)⁻¹) u := by
  have hd := ((hasDerivAt_arctan (exp (-u))).comp u
    ((hasDerivAt_id' u).neg.exp)).neg
  have h₁ : 2 * cosh u = (exp (-u))⁻¹ + exp (-u) := by
    rw [cosh_eq, exp_neg, inv_inv]
    ring
  have h₂ : (2 * cosh u)⁻¹ =
      -(1 / (1 + exp (-u)^2) * (exp (-u) * -1)) := by
    rw [h₁]
    have he := exp_pos (-u)
    field_simp
  rw [h₂]
  exact hd

private theorem sech_half_limit :
    Tendsto (fun u : ℝ => -arctan (exp (-u))) atTop (𝓝 0) := by
  have hl := tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  simpa only [arctan_zero, neg_zero, Function.comp_def] using
    (continuous_arctan.continuousAt.tendsto.comp hl).neg

private theorem sech_half_int : IntegrableOn (fun u => (2 * cosh u)⁻¹) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun u _ => sech_half_deriv u)
    (fun u _ => (inv_pos.mpr (mul_pos two_pos (cosh_pos u))).le) sech_half_limit

private theorem sech_half_mass :
    (∫ u in Ioi (0 : ℝ), (2 * cosh u)⁻¹) = π / 4 := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun u _ => sech_half_deriv u) sech_half_int sech_half_limit
  simpa only [neg_zero, exp_zero, arctan_one, zero_sub, neg_neg] using h

private noncomputable def density (z u : ℝ) : ℝ := exp (-(2*z) * cosh u)

private theorem density_int (u : ℝ) :
    IntegrableOn (fun z => density z u) (Ioi 0) := by
  have he (z : ℝ) : density z u = exp (-(2*cosh u) * z) := by
    unfold density
    congr 1
    ring
  simp_rw [he]
  exact integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (mul_pos two_pos (cosh_pos u))) _

private theorem density_mass (u : ℝ) :
    (∫ z in Ioi 0, density z u) = (2 * cosh u)⁻¹ := by
  have he (z : ℝ) : density z u = exp (-(2*cosh u) * z) := by
    unfold density
    congr 1
    ring
  simp_rw [he]
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr (mul_pos two_pos (cosh_pos u)))]
  simp

private theorem density_prod :
    Integrable (Function.uncurry density)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  apply (integrable_prod_iff' (Continuous.aestronglyMeasurable ?_)).mpr
  · refine ⟨Eventually.of_forall density_int, ?_⟩
    have he (u z : ℝ) : ‖density z u‖ = density z u := norm_of_nonneg (exp_pos _).le
    simp only [Function.uncurry_apply_pair, he, density_mass]
    exact sech_half_int
  · unfold Function.uncurry density
    fun_prop

theorem kernel_eq (z : ℝ) : kernel z = ∫ u in Ioi 0, density z u := by
  simp only [kernel, macdonaldMoment, macdonaldDensity, pow_zero, mul_one, density]

theorem kernel_integrable : IntegrableOn kernel (Ioi 0) := by
  rw [show kernel = (fun z => ∫ u in Ioi 0, density z u) from funext kernel_eq]
  exact density_prod.integral_prod_left

theorem kernel_mass : (∫ z in Ioi 0, kernel z) = π / 4 := by
  simp_rw [kernel_eq]
  rw [integral_integral_swap density_prod]
  simp_rw [density_mass]
  exact sech_half_mass

theorem kernel_pos {z : ℝ} (hz : 0 < z) : 0 < kernel z :=
  macdonaldMoment_data.pos₀ (mul_pos two_pos hz)

theorem kernel_deriv {z : ℝ} (hz : 0 < z) : HasDerivAt kernel (kernelD z) z := by
  have hd := (macdonaldMoment_data.deriv₀ _ (mul_pos two_pos hz)).comp z
    ((hasDerivAt_id' z).const_mul 2)
  rw [show kernelD z = -macdonaldMoment 1 (2*z) * (2*1) by unfold kernelD; ring]
  exact hd

theorem kernelD_deriv {z : ℝ} (hz : 0 < z) :
    HasDerivAt kernelD (4 * kernel z - kernelD z / z) z := by
  have hd := ((macdonaldMoment_data.deriv₁ _ (mul_pos two_pos hz)).comp z
    ((hasDerivAt_id' z).const_mul 2)).const_mul (-2)
  rw [show 4 * kernel z - kernelD z / z =
      -2 * ((-macdonaldMoment 0 (2*z) - macdonaldMoment 1 (2*z)/(2*z)) * (2*1)) by
    unfold kernel kernelD
    ring]
  exact hd

theorem kernel_half_integrable : IntegrableOn (fun z => kernel (z/2)) (Ioi 0) := by
  have h := (integrableOn_Ioi_comp_mul_left_iff kernel 0 one_half_pos).mpr
    (by rw [mul_zero]; exact kernel_integrable)
  simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using h

theorem kernel_shift {z : ℝ} (hz : 0 < z) : kernel z * exp z ≤ kernel (z/2) := by
  rw [kernel_eq, kernel_eq, ← integral_mul_const]
  refine integral_mono_ae (Integrable.mul_const (macdonaldMoment_data.integrable₀ _
    (mul_pos two_pos hz)) _) (macdonaldMoment_data.integrable₀ _ (mul_pos two_pos (half_pos hz))) ?_
  filter_upwards with u
  unfold density
  rw [← exp_add]
  exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left (one_le_cosh u) hz.le])

theorem kernelD_bound {z : ℝ} (hz : 0 < z) :
    z * |kernelD z| ≤ 2 * kernel (z/2) := by
  have hp := (macdonaldMoment_data.pos₀ (mul_pos two_pos hz)).trans
    (macdonaldMoment_data.lt₁ (mul_pos two_pos hz))
  rw [kernelD, abs_mul, abs_neg, abs_of_pos two_pos, abs_of_pos hp,
    kernel, macdonaldMoment_data.integral₁ _ (mul_pos two_pos hz),
    macdonaldMoment_data.integral₀ _ (mul_pos two_pos (half_pos hz))]
  rw [show ∀ y : ℝ, z * (2 * y) = 2 * (z * y) by intro y; ring]
  apply mul_le_mul_of_nonneg_left _ two_pos.le
  rw [← integral_const_mul]
  refine integral_mono_ae (Integrable.const_mul (macdonaldMoment_data.integrable₁ _
    (mul_pos two_pos hz)) _) (macdonaldMoment_data.integrable₀ _ (mul_pos two_pos (half_pos hz))) ?_
  filter_upwards with u
  calc
    _ = exp (-(2*z) * cosh u) * (z * cosh u) := by ring
    _ ≤ exp (-(2*z) * cosh u) * exp (z * cosh u) :=
      mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp (z * cosh u)]) (exp_pos _).le
    _ = _ := by rw [← exp_add, show -(2*z) * cosh u + z * cosh u = -(2*(z/2)) * cosh u by ring]

/-- The weak logarithmic singularity at 0 is annihilated by a single z. -/
theorem kernel_vanish_zero :
    Tendsto (fun z => z * kernel z) (𝓝[>] 0) (𝓝 0) := by
  have hd := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioi (0:ℝ))) (l := 𝓝[>] (0:ℝ))
    (F := fun z u => z * density z u) (f := fun _ => (0:ℝ))
    (fun u => (2 * cosh u)⁻¹)
    (Eventually.of_forall fun z => Continuous.aestronglyMeasurable (by unfold density; fun_prop))
    (by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz' : 0 < z := hz
      filter_upwards with u
      unfold density
      rw [norm_of_nonneg (mul_pos hz' (exp_pos _)).le, neg_mul, exp_neg,
        ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (exp_pos _) (mul_pos two_pos (cosh_pos _))]
      linarith only [add_one_le_exp (2*z*cosh u)])
    sech_half_int
    (by
      filter_upwards with u
      have h := (show Continuous (fun z => z * density z u) by unfold density; fun_prop)
      simpa only [zero_mul] using (h.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto)
  simpa only [integral_const_mul, ← kernel_eq, integral_zero] using hd

end FPW.Nicholson
