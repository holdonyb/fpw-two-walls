import FPW.NicholsonWeight
import FPW.NicholsonMass

/-! Rescaling, dominated differentiation and the exact leading term. -/
namespace FPW.Nicholson

open Real MeasureTheory Filter Set
open scoped Topology

noncomputable def avg (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ z in Ioi 0, kernel z * f (z/r)

theorem avg_continuousOn {f : ℝ → ℝ} (hf : Continuous f) (r : ℝ) :
    ContinuousOn (fun z => kernel z * f (z/r)) (Ioi 0) := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  exact (kernel_deriv hz).continuousAt.mul (by fun_prop)

theorem avg_bound {f : ℝ → ℝ} (hf : Slow f) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ≥ a, ∀ z > 0, ‖kernel z * f (z/r)‖ ≤ C * kernel (z/2) := by
  obtain ⟨C, hC, h⟩ := hf.scaled_bound ha
  refine ⟨C, hC, fun r hr z hz => ?_⟩
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (kernel_pos hz)]
  calc
    _ ≤ kernel z * (C * exp z) := mul_le_mul_of_nonneg_left (h r hr z hz.le) (kernel_pos hz).le
    _ = C * (kernel z * exp z) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (kernel_shift hz) hC.le

theorem avg_integrable {f : ℝ → ℝ} (h : Continuous f) (hf : Slow f) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun z => kernel z * f (z/r)) (Ioi 0) := by
  obtain ⟨C, _, hb⟩ := avg_bound hf hr
  refine Integrable.mono' (Integrable.const_mul kernel_half_integrable C)
    ((avg_continuousOn h r).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  exact hb r le_rfl z hz

theorem avg_limit {f : ℝ → ℝ} (h : Continuous f) (hf : Slow f) :
    Tendsto (avg f) atTop (𝓝 (π / 4 * f 0)) := by
  obtain ⟨C, _, hb⟩ := avg_bound hf zero_lt_one
  have hd := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioi (0:ℝ))) (l := atTop)
    (F := fun r z => kernel z * f (z/r)) (f := fun z => kernel z * f 0)
    (fun z => C * kernel (z/2))
    (Eventually.of_forall fun r => (avg_continuousOn h r).aestronglyMeasurable measurableSet_Ioi)
    (by
      filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      exact hb r hr z hz)
    (Integrable.const_mul kernel_half_integrable C)
    (by
      filter_upwards with z
      exact ((h.tendsto 0).comp ((tendsto_id : Tendsto (fun r : ℝ => r) atTop atTop
        ).const_div_atTop z)).const_mul (kernel z))
  rw [integral_mul_const, kernel_mass] at hd
  exact hd

theorem avg_deriv {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (hc : Continuous f') (hf : Slow f) (hf' : Slow f') {r : ℝ} (hr : 0 < r) :
    HasDerivAt (avg f) (-(avg (fun x => x * f' x) r) / r) r := by
  have h : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
  have hs : Continuous (fun x => x * f' x) := continuous_id.mul hc
  obtain ⟨C, hC, hb⟩ := avg_bound (Slow.linear.mul hf') (half_pos hr)
  have hu := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y z => kernel z * f (z/y))
    (F' := fun y z => -(kernel z * (z/y * f' (z/y))) / y)
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (bound := fun z => C * kernel (z/2) / (r/2))
    (Ioi_mem_nhds (half_lt_self hr))
    (Eventually.of_forall fun y => (avg_continuousOn h y).aestronglyMeasurable measurableSet_Ioi)
    (avg_integrable h hf hr)
    (ContinuousOn.aestronglyMeasurable
      ((avg_continuousOn hs r).neg.div_const _) measurableSet_Ioi)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      intro y hy
      have hy' : r/2 < y := hy
      rw [norm_div, norm_neg, Real.norm_of_nonneg ((half_pos hr).trans hy').le]
      exact (div_le_div_of_nonneg_right (hb y hy'.le z hz) ((half_pos hr).trans hy').le).trans
        (div_le_div_of_nonneg_left (mul_pos hC (kernel_pos (half_pos hz))).le
          (half_pos hr) hy'.le))
    ((Integrable.const_mul kernel_half_integrable C).div_const (r/2))
    (by
      filter_upwards with z
      intro y hy
      have hy' : 0 < y := (half_pos hr).trans hy
      convert! ((hd (z/y)).comp y ((hasDerivAt_const y z).div
        (hasDerivAt_id' y) hy'.ne')).const_mul (kernel z) using 1
      ring)
  have hd' := hu.2
  rw [integral_div, integral_neg] at hd'
  exact hd'

/-- The normalized integral is the average of the fixed weight against K₀(2z). -/
theorem avg_eq_nicholson (n : ℕ) {r : ℝ} (hr : 0 < r) :
    avg (w n) r = r * ∫ t in Ioi 0, nicholsonIntegrand (macdonaldMoment 0) r n t := by
  let g := fun z => kernel z * w n (z/r)
  let u := fun t => r * sinh t
  let du := fun t => r * cosh t
  have hlim : Tendsto u atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (max 0 (b/r))] with t ht
    exact (div_le_iff₀' hr).mp ((le_max_right _ _).trans ht |>.trans
      (self_le_sinh_iff.mpr ((le_max_left _ _).trans ht)))
  have he (t : ℝ) : (g ∘ u) t * du t =
      r * nicholsonIntegrand (macdonaldMoment 0) r n t := by
    simp only [Function.comp_apply, g, u, du, kernel, w, order, nicholsonIntegrand]
    rw [mul_div_cancel_left₀ _ hr.ne', arsinh_sinh,
      show 2 * (r * sinh t) = r * (2*sinh t) by ring]
    have hp := cosh_pos t
    field_simp
  have h₁ : ContinuousOn g (u '' Ioi 0) := by
    apply (avg_continuousOn (w_cont n) r).mono
    rintro _ ⟨x,hx,rfl⟩
    exact mul_pos hr (sinh_pos_iff.mpr hx)
  have h₂ : IntegrableOn g (u '' Ici 0) := by
    apply (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
      (avg_integrable (w_cont n) (w_slow n) hr)).mono_set
    rintro _ ⟨x,hx,rfl⟩
    exact mul_nonneg hr.le (sinh_nonneg_iff.mpr hx)
  have h₃ : IntegrableOn (fun t => (g ∘ u) t * du t) (Ici 0) := by
    simp_rw [he]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi (Integrable.const_mul
      (nicholson_integrable hr n) r)
  have hj := integral_comp_mul_deriv_Ioi (f := u) (f' := du) (g := g)
    (by unfold u; fun_prop) hlim
    (fun t _ => ((hasDerivAt_sinh t).const_mul r).hasDerivWithinAt) h₁ h₂ h₃
  simp_rw [he, show u 0 = 0 by simp [u], integral_const_mul] at hj
  exact hj.symm

end FPW.Nicholson
