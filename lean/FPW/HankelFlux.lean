import FPW.Hankel

/-!
# Flux at the origin

The logarithmic normalization is also the limit of the radial flux. Both
limits are taken along positive radii.
-/

open Filter Complex
open scoped Real Topology

noncomputable section
namespace FPW.Hankel

theorem sqrt_small : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h : Tendsto Real.sqrt (𝓝 (0 : ℝ)) (𝓝 (Real.sqrt 0)) :=
    Real.continuous_sqrt.continuousAt
  rw [Real.sqrt_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

theorem scaled_bound_limit {f : ℝ → ℂ} {K : ℝ}
    (hb : ∀ r, 0 < r → ‖f r‖ ≤ K / Real.sqrt r) :
    Tendsto (fun r : ℝ ↦ (r : ℂ) * f r) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hlim : Tendsto (fun r ↦ Real.sqrt r * K) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using sqrt_small.mul_const K
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hp : 0 < r := hr
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.le]
  apply (mul_le_mul_of_nonneg_left (hb r hp) hp.le).trans
  apply le_of_eq
  rw [← mul_div_assoc, div_eq_iff (Real.sqrt_pos.mpr hp).ne']
  calc
    r * K = Real.sqrt r ^ 2 * K := by rw [Real.sq_sqrt hp.le]
    _ = _ := by ring

theorem flux_limit : Tendsto flux (𝓝[>] (0 : ℝ)) (𝓝 beta) := by
  have hlim : Tendsto (fun r : ℝ ↦ r * (3 * Real.sqrt π)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds :
      𝓝[>] (0 : ℝ) ≤ 𝓝 0)).mul_const (3 * Real.sqrt π)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with r hr
  have hn := Complex.ofReal_ne_zero.mpr hr.1.ne'
  have he : flux r - beta = (r : ℂ) * partD r := by
    rw [flux, partD, mul_sub, mul_div_cancel₀ _ hn]
  rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
  exact mul_le_mul_of_nonneg_left (partD_coarse hr.1 hr.2) hr.1.le

end FPW.Hankel

namespace FPW

theorem hankel0_scaled_limit :
    Tendsto (fun r : ℝ ↦ (r : ℂ) * hankel0 r) (𝓝[>] 0) (𝓝 0) :=
  Hankel.scaled_bound_limit (fun _ hr ↦ hankel0_bound hr)

theorem hankel0_flux_limit :
    Tendsto (fun r : ℝ ↦ (r : ℂ) * hankel0D r) (𝓝[>] 0) (𝓝 1) := by
  have h := Hankel.flux_limit.div_const Hankel.beta
  rw [div_self Hankel.beta_ne] at h
  simpa only [Hankel.flux, hankel0D, mul_div_assoc] using h

end FPW
