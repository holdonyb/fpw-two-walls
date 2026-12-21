import FPW.NicholsonTransport
import FPW.NicholsonWeight

/-! From the complex Bessel equation and an outgoing amplitude at infinity
to the real symmetric-square system. No Nicholson identity is used here. -/
namespace FPW.Nicholson

open Real Set Filter
open scoped Topology

/-- Real-argument Bessel equation for an outgoing mode. Only the leading
amplitude and Sommerfeld limit are needed, without a differentiated expansion. -/
structure OutgoingBessel (n : ℕ) (H P : ℝ → ℂ) : Prop where
  first : ∀ r > 0, HasDerivAt H (P r) r
  second : ∀ r > 0, HasDerivAt P
    ((-1/r) • P r - (1 - (n : ℝ)^2/r^2) • H r) r
  amplitude : Tendsto (fun r => √r * ‖H r‖) atTop (𝓝 (√(2/π)))
  outgoing : Tendsto (fun r => √r * ‖P r - Complex.I * H r‖) atTop (𝓝 0)

noncomputable def wave (H : ℝ → ℂ) (r : ℝ) : ℂ := √r • H r
noncomputable def velocity (H P : ℝ → ℂ) (r : ℝ) : ℂ :=
  √r • P r + ((1/2 : ℝ) / r) • wave H r

noncomputable def phasePair (u v : ℂ) : ℝ := u.re * v.re + u.im * v.im

namespace OutgoingBessel

variable {n : ℕ} {H P : ℝ → ℂ}

private theorem sqrt_deriv {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x => √x) (((1/2)/r)*√r) r := by
  have he : (1/2)/r*√r = 1/(2*√r) := by
    have hs := sqrt_pos.mpr hr
    field_simp
    rw [sq_sqrt hr.le]
  rw [he]
  exact hasDerivAt_sqrt hr.ne'

private theorem wave_deriv (h : OutgoingBessel n H P) {r : ℝ} (hr : 0 < r)
    (L : ℂ →L[ℝ] ℝ) :
    HasDerivAt (fun t => L (wave H t)) (L (velocity H P r)) r := by
  have hh : HasDerivAt (fun t => L (H t)) (L (P r)) r :=
    L.hasFDerivAt.comp_hasDerivAt r (h.first r hr)
  simp only [velocity, wave, map_smul, map_add, smul_eq_mul]
  convert! (sqrt_deriv hr).mul hh using 1
  ring

private theorem velocity_deriv (h : OutgoingBessel n H P) {r : ℝ} (hr : 0 < r)
    (L : ℂ →L[ℝ] ℝ) :
    HasDerivAt (fun t => L (velocity H P t)) (-(1 + potential n / r^2) * L (wave H r)) r := by
  have hp : HasDerivAt (fun t => L (P t))
      (L ((-1/r) • P r - (1 - (n : ℝ)^2/r^2) • H r)) r :=
    L.hasFDerivAt.comp_hasDerivAt r (h.second r hr)
  have hf := ((hasDerivAt_const r (1/2 : ℝ)).div (hasDerivAt_id' r) hr.ne')
  have hd := ((sqrt_deriv hr).mul hp).add (hf.mul (h.wave_deriv hr L))
  simp only [velocity, map_add, map_smul, smul_eq_mul]
  convert! hd using 1
  simp only [velocity, wave, potential, order, map_sub, map_add, map_smul, smul_eq_mul, Pi.div_apply]
  field_simp
  ring

private theorem amp (h : OutgoingBessel n H P) :
    Tendsto (fun r => ‖wave H r‖) atTop (𝓝 (√(2/π))) := by
  simpa only [wave, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _)] using h.amplitude

private theorem residual (h : OutgoingBessel n H P) :
    Tendsto (fun r => ‖velocity H P r - Complex.I * wave H r‖) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun r => √r • (P r - Complex.I * H r)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _)] using h.outgoing
  have h₂ : Tendsto (fun r => ((1/2:ℝ)/r) • wave H r) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hl := ((tendsto_id : Tendsto (fun r : ℝ => r) atTop atTop).const_div_atTop (1/2)).norm
    simpa only [norm_smul, norm_zero, zero_mul, id_eq] using hl.mul h.amp
  rw [← tendsto_zero_iff_norm_tendsto_zero]
  have he (r : ℝ) : velocity H P r - Complex.I * wave H r =
      √r • (P r - Complex.I * H r) + ((1/2:ℝ)/r) • wave H r := by
    simp only [velocity, smul_sub, wave, mul_smul_comm]
    abel
  simp_rw [he]
  simpa only [add_zero] using h₁.add h₂

private theorem velocity_limit (h : OutgoingBessel n H P) :
    Tendsto (fun r => ‖velocity H P r‖) atTop (𝓝 (√(2/π))) := by
  have hd : Tendsto (fun r => ‖velocity H P r‖ - ‖wave H r‖) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun r => ?_) h.residual
    simpa only [Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul] using
      abs_norm_sub_norm_le (velocity H P r) (Complex.I * wave H r)
  simpa only [sub_add_cancel, zero_add] using hd.add h.amp

private theorem pair_limit (h : OutgoingBessel n H P) :
    Tendsto (fun r => phasePair (wave H r) (velocity H P r)) atTop (𝓝 0) := by
  have hh : Tendsto (fun r => ‖wave H r‖ * ‖velocity H P r - Complex.I * wave H r‖)
      atTop (𝓝 0) := by simpa only [mul_zero] using h.amp.mul h.residual
  refine squeeze_zero_norm (fun r => ?_) hh
  have he (u v : ℂ) : phasePair u v = (star u * (v - Complex.I * u)).re := by
    simp only [phasePair, Complex.mul_re, Complex.sub_re, Complex.I_re, Complex.I_im,
      Complex.sub_im, Complex.I_mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  rw [he, Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_star]

private theorem pair_sq (z : ℂ) : phasePair z z = ‖z‖^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  rfl

/-- The transformed Bessel field has the three limiting moments 2/π, 0, 2/π. -/
theorem transport (h : OutgoingBessel n H P) :
    Transport (potential n) (2/π)
      (fun r => phasePair (wave H r) (wave H r))
      (fun r => phasePair (wave H r) (velocity H P r))
      (fun r => phasePair (velocity H P r) (velocity H P r)) where
  dx r hr := by
    have hr₁ := h.wave_deriv hr Complex.reCLM
    have hi₁ := h.wave_deriv hr Complex.imCLM
    convert! (hr₁.mul hr₁).add (hi₁.mul hi₁) using 1
    simp only [phasePair, Complex.reCLM_apply, Complex.imCLM_apply]
    ring
  dy r hr := by
    convert! ((h.wave_deriv hr Complex.reCLM).mul (h.velocity_deriv hr Complex.reCLM)).add
      ((h.wave_deriv hr Complex.imCLM).mul (h.velocity_deriv hr Complex.imCLM)) using 1
    simp only [phasePair, Complex.reCLM_apply, Complex.imCLM_apply]
    ring
  dz r hr := by
    have hr₂ := h.velocity_deriv hr Complex.reCLM
    have hi₂ := h.velocity_deriv hr Complex.imCLM
    convert! (hr₂.mul hr₂).add (hi₂.mul hi₂) using 1
    simp only [phasePair, Complex.reCLM_apply, Complex.imCLM_apply]
    ring
  xlim := by
    simp_rw [pair_sq]
    simpa only [sq_sqrt (div_pos two_pos pi_pos).le] using h.amp.pow 2
  ylim := h.pair_limit
  zlim := by
    simp_rw [pair_sq]
    simpa only [sq_sqrt (div_pos two_pos pi_pos).le] using h.velocity_limit.pow 2

theorem wave_sq (H : ℝ → ℂ) {r : ℝ} (hr : 0 < r) :
    phasePair (wave H r) (wave H r) = r * ‖H r‖^2 := by
  rw [pair_sq, wave, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _),
    mul_pow, sq_sqrt hr.le]

end OutgoingBessel
end FPW.Nicholson
