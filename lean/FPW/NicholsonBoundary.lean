import FPW.NicholsonMoment

/-! Boundary cancellation for the Nicholson differential equation. -/
namespace FPW.Nicholson

open Real Set MeasureTheory Filter
open scoped Topology

/-- Combining both integrations by parts first avoids any unproved integral
of a singular second derivative of K₀. -/
noncomputable def primitive (n : ℕ) (r z : ℝ) : ℝ :=
  r*z*kernelD z*w₁ n (z/r) - z*kernel z*w₂ n (z/r)

theorem primitive_deriv (n : ℕ) {r z : ℝ} (hr : 0 < r) (hz : 0 < z) :
    HasDerivAt (primitive n r) (kernel z * combination n r (z/r)) z := by
  have h₁ := (w₁_deriv n (z/r)).comp z ((hasDerivAt_id' z).div_const r)
  have h₂ := (w₂_deriv n (z/r)).comp z ((hasDerivAt_id' z).div_const r)
  have hd := ((((hasDerivAt_id' z).const_mul r).mul (kernelD_deriv hz)).mul h₁).sub
    (((hasDerivAt_id' z).mul (kernel_deriv hz)).mul h₂)
  rw [combination_eq]
  convert! hd using 1
  simp only [Pi.mul_apply, Function.comp_apply]
  field_simp
  ring

private theorem half_shifted (n : ℕ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun z => kernel (z/2) * w₁ n (z/r)) (Ioi 0) := by
  have hs := avg_integrable (w₁_cont n) (w₁_slow n) (half_pos hr)
  have ht := (integrableOn_Ioi_comp_mul_left_iff
    (fun z => kernel z * w₁ n (z/(r/2))) 0 one_half_pos).mpr (by rw [mul_zero]; exact hs)
  have h₁ (z : ℝ) : 1/2 * z = z/2 := by ring
  have h₂ (z : ℝ) : z/2/(r/2) = z/r := by ring
  simpa only [h₁, h₂] using ht

theorem primitive_integrable (n : ℕ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (primitive n r) (Ioi 0) := by
  have hA : IntegrableOn (fun z => r*z*kernelD z*w₁ n (z/r)) (Ioi 0) := by
    refine Integrable.mono (Integrable.const_mul (half_shifted n hr) (2*r))
      (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi) ?_
    · intro z hz
      have hd := (kernelD_deriv hz).continuousAt
      have hw := w₁_cont n
      apply ContinuousAt.continuousWithinAt
      fun_prop
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      have hz' : 0 < z := hz
      simp only [Real.norm_eq_abs, abs_mul, abs_of_pos hr, abs_of_pos hz', abs_of_pos (two_pos : (0:ℝ) < 2),
        abs_of_pos (kernel_pos (half_pos hz'))]
      linarith only [mul_le_mul_of_nonneg_right (kernelD_bound hz')
        (mul_nonneg hr.le (abs_nonneg (w₁ n (z/r))))]
  have hB : IntegrableOn (fun z => z*kernel z*w₂ n (z/r)) (Ioi 0) := by
    have hw := avg_integrable (continuous_id.mul (w₂_cont n))
      (Slow.linear.mul (w₂_slow n)) hr
    have he (z : ℝ) : z*kernel z*w₂ n (z/r) = r*(kernel z*(z/r * w₂ n (z/r))) := by
      field_simp
    simp_rw [he]
    exact Integrable.const_mul hw r
  exact Integrable.sub hA hB

private theorem tendsto_div_pos {r : ℝ} (hr : 0 < r) :
    Tendsto (fun z => z/r) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [zero_div] using
      (show Continuous (fun z : ℝ => z/r) by fun_prop).continuousWithinAt
        (s := Ioi 0) (x := 0) |>.tendsto
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact div_pos hz hr

private theorem w₁_quot_limit (n : ℕ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun z => w₁ n (z/r) / (z/r)) (𝓝[>] 0) (𝓝 (w₂ n 0)) := by
  have hq : Tendsto (fun z => z/r) (𝓝[>] 0) (𝓝[≠] 0) := by
    apply (tendsto_div_pos hr).mono_right
    exact nhdsWithin_mono _ (fun _ hz => ne_of_gt hz)
  have hs := ((w₁_deriv n 0).tendsto_slope).comp hq
  simpa only [Function.comp_def, slope_def_field, w₁_zero, sub_zero] using hs

/-- At zero, z K₀(2z) → 0 and the evenness of w gives w'(z/r) = O(z).
This disposes of the singular K₁ term without a pointwise asymptotic. -/
theorem primitive_limit_zero (n : ℕ) {r : ℝ} (hr : 0 < r) :
    Tendsto (primitive n r) (𝓝[>] 0) (𝓝 0) := by
  have hA : Tendsto (fun z => r*z*kernelD z*w₁ n (z/r)) (𝓝[>] 0) (𝓝 0) := by
    have hk := kernel_vanish_zero.comp (tendsto_div_pos two_pos)
    have hlim : Tendsto (fun z => 4 * (z/2 * kernel (z/2) * |w₁ n (z/r) / (z/r)|))
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [Function.comp_def, zero_mul, mul_zero] using
        (hk.mul (w₁_quot_limit n hr).abs).const_mul 4
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : 0 < z := hz
    simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hz', abs_of_pos hr]
    calc
      _ ≤ r * (2 * kernel (z/2)) * |w₁ n (z/r)| := by
        linarith only [mul_le_mul_of_nonneg_right (kernelD_bound hz')
          (mul_nonneg hr.le (abs_nonneg (w₁ n (z/r))))]
      _ = _ := by field_simp; ring
  have hv := ((w₂_cont n).tendsto 0).comp
    ((tendsto_div_pos hr).mono_right nhdsWithin_le_nhds)
  have hb := kernel_vanish_zero.mul hv
  simpa only [Function.comp_def, zero_mul, sub_zero] using! hA.sub hb

/-- The fourth moment identity. The primitive tends to zero at infinity
because both it and its derivative are absolutely integrable. -/
theorem avg_recurrence (n : ℕ) {r : ℝ} (hr : 0 < r) :
    (4*potential n)*avg (w n) r + (6+4*potential n+4*r^2)*avg (v₁ n) r +
      6*avg (v₂ n) r + avg (v₃ n) r = 0 := by
  have hu := avg_integrable (combination_test n r).cont (combination_test n r).growth hr
  have hd : ∀ z ∈ Ioi (0:ℝ),
      HasDerivAt (primitive n r) (kernel z * combination n r (z/r)) z :=
    fun _ hz => primitive_deriv n hr hz
  have hi := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
    (f' := fun z => kernel z * combination n r (z/r)) hd hu (primitive_integrable n hr)
  have he := integral_Ioi_deriv_mul_eq_sub
    (u' := fun z => kernel z * combination n r (z/r)) (v := (1 : ℝ → ℝ)) (v' := 0)
    (a' := 0) (b' := 0) hd (fun z _ => hasDerivAt_const z (1:ℝ))
    (by simpa only [mul_one, mul_zero, add_zero] using hu)
    (by simpa only [mul_one] using primitive_limit_zero n hr)
    (by simpa only [mul_one] using hi)
  rw [← avg_combination n hr]
  simpa only [Pi.one_apply, Pi.zero_apply, mul_one, mul_zero, add_zero, sub_zero, avg] using he

end FPW.Nicholson
