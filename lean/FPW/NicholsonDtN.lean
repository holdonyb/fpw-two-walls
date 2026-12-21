import FPW.NicholsonIdentity

/-! Quantitative estimates for the outgoing circular Dirichlet-to-Neumann
multiplier. The real part follows by differentiating the rescaled identity.
The imaginary part follows from the outgoing flux and the radial equation. -/
namespace FPW.Nicholson

open Real Set Filter MeasureTheory
open scoped Topology

private theorem weight_radial_bound (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 < w n x + v₁ n x ∧ w n x + v₁ n x ≤ (1 + order n) * w n x := by
  have hw : 0 < w n x := div_pos (cosh_pos _) (cosh_pos _)
  have hc : 0 ≤ order n := by unfold order; positivity
  have hs := sinh_nonneg_iff.mpr (mul_nonneg hc (arsinh_nonneg_iff.mpr hx))
  have hd : 0 < 1+x^2 := by positivity
  have he : (1 + x^2)*w n x = cosh (arsinh x) * cosh (order n * arsinh x) := by
    have ht := cosh_pos (arsinh x)
    have hsq : 1+x^2 = cosh (arsinh x)^2 := by rw [cosh_sq, sinh_arsinh, add_comm]
    rw [hsq, w]
    field_simp
  have hu : x * sinh (order n * arsinh x) ≤ (1+x^2)*w n x := by
    rw [he]
    have h₁ : x ≤ cosh (arsinh x) := by simpa only [sinh_arsinh] using (sinh_lt_cosh (arsinh x)).le
    exact mul_le_mul h₁ (sinh_lt_cosh _).le hs (cosh_pos _).le
  unfold v₁ w₁
  rw [← mul_div_assoc]
  constructor
  · rw [add_comm (w n x), ← neg_lt_iff_pos_add, lt_div_iff₀ hd]
    linarith only [hw, mul_nonneg hx (mul_nonneg hc hs)]
  · rw [← le_sub_iff_add_le', div_le_iff₀ hd]
    linarith only [mul_le_mul_of_nonneg_left hu hc, mul_nonneg (sq_nonneg x) hw.le]

private theorem radial_avg_bound (n : ℕ) {r : ℝ} (hr : 0 < r) :
    0 < avg (w n) r + avg (v₁ n) r ∧
      avg (w n) r + avg (v₁ n) r ≤ (1+order n) * avg (w n) r := by
  let f := fun x => 1*w n x + 1*v₁ n x
  have ht : Test f := (w_test n).lin (v₁_test n) 1 1
  have hi := avg_integrable ht.cont ht.growth hr
  have he : avg (w n) r + avg (v₁ n) r = avg f r := by
    simpa only [f, one_mul] using ((w_test n).avg_lin (v₁_test n) 1 1 hr).symm
  rw [he]
  have hp (z : ℝ) (hz : 0 < z) : 0 < f (z/r) ∧ f (z/r) ≤ (1+order n) * w n (z/r) := by
    simpa only [f, one_mul] using weight_radial_bound n (div_pos hz hr).le
  constructor
  · have hpos : ∀ᵐ z ∂volume.restrict (Ioi (0:ℝ)), 0 < kernel z * f (z/r) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      exact mul_pos (kernel_pos hz) (hp z hz).1
    have hle : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioi (0:ℝ))]
        (fun z => kernel z * f (z/r)) := hpos.mono (fun _ h => h.le)
    refine (integral_nonneg_of_ae hle).lt_of_ne ?_
    intro hz
    letI : NeZero ((volume : Measure ℝ).restrict (Ioi 0)) :=
      ⟨by simp [Measure.restrict_eq_zero, Real.volume_Ioi]⟩
    obtain ⟨_, h₁, h₂⟩ := (hpos.and ((integral_eq_zero_iff_of_nonneg_ae hle hi).mp hz.symm)).exists
    exact h₁.ne h₂.symm
  · unfold avg
    rw [← integral_const_mul]
    refine integral_mono_ae hi (Integrable.const_mul (avg_integrable (w_cont n) (w_slow n) hr) _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    rw [mul_left_comm (1+order n)]
    exact mul_le_mul_of_nonneg_left (hp z hz).2 (kernel_pos hz).le

namespace OutgoingBessel

variable {n : ℕ} {H P : ℝ → ℂ}

theorem mode_ne_zero (h : OutgoingBessel n H P) {r : ℝ} (hr : 0 < r) : H r ≠ 0 := by
  have hp : 0 < ‖H r‖ ^ 2 := by
    rw [h.nicholson hr]
    exact mul_pos (by positivity) (nicholson_integral_pos hr n)
  intro hz
  simp [hz] at hp

private theorem identity_scaled (h : OutgoingBessel n H P) {r : ℝ} (hr : 0 < r) :
    r * ‖H r‖^2 = 8/π^2 * avg (w n) r := by
  rw [h.nicholson hr, avg_eq_nicholson n hr]
  ring

private theorem differentiated (h : OutgoingBessel n H P) {r : ℝ} (hr : 0 < r) :
    -2*r^2 * phasePair (H r) (P r) =
      8/π^2 * (avg (w n) r + avg (v₁ n) r) := by
  have hR := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (h.first r hr)
  have hI := Complex.imCLM.hasFDerivAt.comp_hasDerivAt r (h.first r hr)
  have hs : HasDerivAt (fun t => ‖H t‖^2) (2*phasePair (H r) (P r)) r := by
    simp only [Complex.sq_norm, Complex.normSq_apply]
    convert! (hR.mul hR).add (hI.mul hI) using 1
    simp only [phasePair, Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply]
    ring
  have hd : HasDerivAt (fun t => 8/π^2 * avg (w n) t)
      (1 * ‖H r‖^2 + r * (2 * phasePair (H r) (P r))) r := by
    refine ((hasDerivAt_id' r).mul hs).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact (h.identity_scaled ht).symm
  have he := hd.unique ((avg_w_deriv n hr).const_mul (8/π^2))
  have hmul := congrArg (r * ·) he
  rw [show r * (8/π^2 * (-avg (v₁ n) r / r)) = -(8/π^2 * avg (v₁ n) r) by
    field_simp] at hmul
  linarith only [hmul, h.identity_scaled hr]

/-- The real part is strictly negative, with a uniform linear bound in n. -/
theorem dtn_real (h : OutgoingBessel n H P) {r : ℝ} (hr : 0 < r) :
    -(1+2*(n:ℝ))/(2*r) ≤ (P r / H r).re ∧ (P r / H r).re < 0 := by
  have hpos := sq_pos_of_pos (norm_pos_iff.mpr (h.mode_ne_zero hr))
  have he : (P r / H r).re = phasePair (H r) (P r) / ‖H r‖^2 := by
    rw [Complex.div_re, ← add_div, Complex.normSq_eq_norm_sq, phasePair]
    ring
  rw [he]
  have hh := h.differentiated hr
  have hb := radial_avg_bound n hr
  have hc : 0 < 8/π^2 := by positivity
  constructor
  · have hk := mul_le_mul_of_nonneg_left hb.2 hc.le
    rw [mul_left_comm (8/π^2) (1+order n), ← h.identity_scaled hr, ← hh, order] at hk
    rw [div_le_div_iff₀ (mul_pos two_pos hr) hpos]
    apply le_of_mul_le_mul_left _ hr
    linarith only [hk]
  · apply div_neg_of_neg_of_pos _ hpos
    have hp := mul_pos hc hb.1
    rw [← hh] at hp
    apply lt_of_not_ge
    intro hn
    linarith only [hp, mul_nonneg (sq_nonneg r) hn]

private noncomputable def flux (H P : ℝ → ℂ) (r : ℝ) : ℝ :=
  r * ((H r).re * (P r).im - (H r).im * (P r).re)

private theorem flux_deriv (h : OutgoingBessel n H P) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (flux H P) 0 r := by
  have hR := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (h.first r hr)
  have hI := Complex.imCLM.hasFDerivAt.comp_hasDerivAt r (h.first r hr)
  have pR := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (h.second r hr)
  have pI := Complex.imCLM.hasFDerivAt.comp_hasDerivAt r (h.second r hr)
  convert! (hasDerivAt_id' r).mul ((hR.mul pI).sub (hI.mul pR)) using 1
  simp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply, map_sub, map_smul, smul_eq_mul,
    Complex.reCLM_apply, Complex.imCLM_apply]
  field_simp
  ring

private theorem flux_limit (h : OutgoingBessel n H P) :
    Tendsto (flux H P) atTop (𝓝 (2/π)) := by
  have hm : Tendsto (fun r => r * ‖H r‖^2) atTop (𝓝 (2/π)) := by
    have he := h.amplitude.pow 2
    rw [sq_sqrt (div_pos two_pos pi_pos).le] at he
    apply he.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
    rw [mul_pow, sq_sqrt hr]
  have hs : Tendsto (fun r => √r * ‖H r‖ * (√r * ‖P r - Complex.I * H r‖))
      atTop (𝓝 0) := by simpa only [mul_zero] using h.amplitude.mul h.outgoing
  have hd : Tendsto (fun r => flux H P r - r * ‖H r‖^2) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hs
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    have he : flux H P r - r * ‖H r‖^2 =
        r * (star (H r) * (P r - Complex.I * H r)).im := by
      rw [flux, Complex.sq_norm, Complex.normSq_apply, Complex.mul_im,
        Complex.sub_im, Complex.sub_re, Complex.I_mul_re, Complex.I_mul_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    rw [he, Real.norm_eq_abs, abs_mul, abs_of_nonneg hr, mul_mul_mul_comm,
      mul_self_sqrt hr]
    refine mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans ?_) hr
    rw [norm_mul, norm_star]
  simpa only [sub_add_cancel, zero_add] using! hd.add hm

/-- The exact flux is determined by the far-field normalization. -/
theorem radial_flux (h : OutgoingBessel n H P) {r : ℝ} (hr : 0 < r) :
    r * ((H r).re * (P r).im - (H r).im * (P r).re) = 2/π := by
  have he : ∀ᶠ s in atTop, flux H P s = flux H P r := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact (isOpen_Ioi (a := (0:ℝ))).is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun x hx => (h.flux_deriv hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (h.flux_deriv hx).deriv) hs hr
  exact tendsto_nhds_unique tendsto_const_nhds (h.flux_limit.congr' he)

/-- In particular the outgoing multiplier has strictly positive imaginary part. -/
theorem dtn_imag (h : OutgoingBessel n H P) {r : ℝ} (hr : 0 < r) :
    (P r / H r).im = 2 / (π*r*‖H r‖^2) ∧ 0 < (P r / H r).im := by
  have hp := sq_pos_of_pos (norm_pos_iff.mpr (h.mode_ne_zero hr))
  have he : (P r / H r).im = 2 / (π*r*‖H r‖^2) := by
    rw [Complex.div_im, ← sub_div, Complex.normSq_eq_norm_sq]
    have hf := (eq_div_iff pi_pos.ne').mp (h.radial_flux hr)
    rw [← div_div 2 (π*r) (‖H r‖^2)]
    apply congrArg (fun t => t / ‖H r‖^2)
    apply (eq_div_iff (mul_pos pi_pos hr).ne').mpr
    linarith only [hf]
  exact ⟨he, by rw [he]; positivity⟩

end OutgoingBessel

theorem modulus_zero_le {H P : ℕ → ℝ → ℂ}
    (h : ∀ n, OutgoingBessel n (H n) (P n)) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ‖H 0 r‖^2 ≤ ‖H n r‖^2 := by
  rw [(h 0).nicholson hr, (h n).nicholson hr]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine integral_mono_ae (nicholson_integrable hr 0) (nicholson_integrable hr n) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  unfold nicholsonIntegrand
  apply mul_le_mul_of_nonneg_left _ (macdonaldMoment_data.pos₀
    (mul_pos hr (mul_pos two_pos (sinh_pos_iff.mpr ht)))).le
  simpa only [Nat.cast_zero, mul_zero, zero_mul, cosh_zero] using
    one_le_cosh (2 * (n:ℝ) * t)

/-- Explicit linear order growth, uniform in all angular orders at fixed r. -/
theorem dtn_bound {H P : ℕ → ℝ → ℂ}
    (h : ∀ n, OutgoingBessel n (H n) (P n)) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ‖P n r / H n r‖ ≤ (1+2*(n:ℝ))/(2*r) + 2 / (π*r*‖H 0 r‖^2) := by
  have hR := (h n).dtn_real hr
  have hI := (h n).dtn_imag hr
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [abs_of_neg hR.2, abs_of_pos hI.2, hI.1]
  apply add_le_add
  · simpa only [neg_div, neg_neg] using neg_le_neg hR.1
  · exact div_le_div_of_nonneg_left two_pos.le
      (mul_pos (mul_pos pi_pos hr) (sq_pos_of_pos (norm_pos_iff.mpr ((h 0).mode_ne_zero hr))))
      (mul_le_mul_of_nonneg_left (modulus_zero_le h hr n) (mul_pos pi_pos hr).le)

end FPW.Nicholson
