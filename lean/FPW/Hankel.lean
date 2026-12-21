import FPW.HankelLog

/-!
# Outgoing radial Helmholtz kernel with logarithmic coefficient one

The normalization here is fixed at the origin. The far-field coefficient is
therefore a nonzero complex number determined by the integral construction.
Derivatives are with respect to the positive real radius.
-/

open Filter Complex
open scoped Real Topology ComplexConjugate

noncomputable section
namespace FPW

open Hankel

def hankel0 (r : ℝ) : ℂ := raw r / beta
def hankel0D (r : ℝ) : ℂ := rawD r / beta
def hankel0DD (r : ℝ) : ℂ := rawDD r / beta
def hankelGamma : ℂ := (Real.sqrt π : ℂ) / beta
def hankelConstant : ℂ := constant / beta
def hankelLogBound : ℝ := logBound / ‖beta‖

theorem hankelGamma_ne : hankelGamma ≠ 0 :=
  div_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne') beta_ne

theorem hankelGamma_norm : ‖hankelGamma‖ = Real.sqrt π / ‖beta‖ := by
  rw [hankelGamma, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

theorem hankelLogBound_pos : 0 < hankelLogBound :=
  div_pos logBound_pos (norm_pos_iff.mpr beta_ne)

theorem hasDerivAt_hankel0 {r : ℝ} (hr : 0 < r) : HasDerivAt hankel0 (hankel0D r) r :=
  (raw_hasDerivAt hr).div_const beta

theorem hasDerivAt_hankel0D {r : ℝ} (hr : 0 < r) : HasDerivAt hankel0D (hankel0DD r) r :=
  (rawD_hasDerivAt hr).div_const beta

theorem deriv_hankel0 {r : ℝ} (hr : 0 < r) : deriv hankel0 r = hankel0D r :=
  (hasDerivAt_hankel0 hr).deriv

theorem deriv_hankel0D {r : ℝ} (hr : 0 < r) : deriv hankel0D r = hankel0DD r :=
  (hasDerivAt_hankel0D hr).deriv

theorem hankel0_ode {r : ℝ} (hr : 0 < r) :
    (r : ℂ) * hankel0DD r + hankel0D r + r * hankel0 r = 0 := by
  unfold hankel0DD hankel0D hankel0
  rw [← mul_div_assoc, ← add_div, ← mul_div_assoc, ← add_div, raw_ode hr, zero_div]

theorem hankel0_radial_eq {r : ℝ} (hr : 0 < r) :
    deriv (deriv hankel0) r + deriv hankel0 r / (r : ℂ) + hankel0 r = 0 := by
  have hd : deriv hankel0 =ᶠ[𝓝 r] hankel0D := by
    filter_upwards [Ioi_mem_nhds hr] with s hs using deriv_hankel0 hs
  rw [hd.deriv_eq, deriv_hankel0D hr, deriv_hankel0 hr]
  have hn := Complex.ofReal_ne_zero.mpr hr.ne'
  apply (mul_right_inj' hn).mp
  rw [mul_zero, mul_add, mul_add, mul_div_cancel₀ _ hn]
  exact hankel0_ode hr

theorem hankel0_wronskian {r : ℝ} (hr : 0 < r) :
    (r : ℂ) * ((besselJ0 r : ℂ) * hankel0D r + (besselJ1 r : ℂ) * hankel0 r) = 1 := by
  calc
    _ = regularWr r / beta := by
      unfold regularWr flux hankel0 hankel0D
      push_cast
      ring
    _ = 1 := by rw [regularWr_eq hr, div_self beta_ne]

theorem hankel0_self_wronskian {r : ℝ} (hr : 0 < r) :
    (r : ℂ) * (conj (hankel0 r) * hankel0D r - hankel0 r * conj (hankel0D r)) ≠ 0 := by
  have hb : conj beta ≠ 0 := by
    apply norm_pos_iff.mp
    rw [Complex.norm_conj]
    exact norm_pos_iff.mpr beta_ne
  have he : (r : ℂ) * (conj (hankel0 r) * hankel0D r - hankel0 r * conj (hankel0D r)) =
      wr r / (conj beta * beta) := by
    simp only [hankel0, hankel0D, wr, flux, map_div₀, map_mul, Complex.conj_ofReal]
    ring
  rw [he]
  exact div_ne_zero (wr_ne hr) (mul_ne_zero hb beta_ne)

theorem hankel0_ne_zero {r : ℝ} (hr : 0 < r) : hankel0 r ≠ 0 := by
  intro he
  have hn := hankel0_self_wronskian hr
  simp [he] at hn

theorem hankel0_bound {r : ℝ} (hr : 0 < r) :
    ‖hankel0 r‖ ≤ ‖hankelGamma‖ / Real.sqrt r := by
  rw [hankel0, norm_div, hankelGamma_norm]
  apply (div_le_div_of_nonneg_right (raw_norm hr) (norm_nonneg beta)).trans
  exact le_of_eq (by ring)

theorem hankel0_far {r : ℝ} (hr : 0 < r) :
    ‖hankel0 r - hankelGamma * Complex.exp (r * I) / (Real.sqrt r : ℂ)‖ ≤
      ‖hankelGamma‖ / (8 * r * Real.sqrt r) := by
  have he : hankel0 r - hankelGamma * Complex.exp (r * I) / (Real.sqrt r : ℂ) =
      (raw r - wave r * ((Real.sqrt π / Real.sqrt r : ℝ) : ℂ)) / beta := by
    unfold hankel0 hankelGamma wave
    push_cast
    ring
  rw [he, norm_div, hankelGamma_norm]
  apply (div_le_div_of_nonneg_right (raw_far hr) (norm_nonneg beta)).trans
  exact le_of_eq (by ring)

theorem hankel0_radiation {r : ℝ} (hr : 0 < r) :
    ‖hankel0D r - I * hankel0 r‖ ≤ ‖hankelGamma‖ / (2 * r * Real.sqrt r) := by
  rw [hankel0D, hankel0, ← mul_div_assoc, ← sub_div, norm_div, hankelGamma_norm]
  apply (div_le_div_of_nonneg_right (raw_radiation hr) (norm_nonneg beta)).trans
  exact le_of_eq (by ring)

theorem hankel0D_far {r : ℝ} (hr : 0 < r) :
    ‖hankel0D r - I * (hankelGamma * Complex.exp (r * I) / (Real.sqrt r : ℂ))‖ ≤
      5 * ‖hankelGamma‖ / (8 * r * Real.sqrt r) := by
  rw [← dist_eq_norm]
  apply (dist_triangle _ (I * hankel0 r) _).trans
  rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_I, one_mul]
  apply (add_le_add (hankel0_radiation hr) (hankel0_far hr)).trans
  exact le_of_eq (by ring)

theorem hankel0_log_limit :
    Tendsto (fun r : ℝ ↦ hankel0 r - (Real.log r : ℂ)) (𝓝[>] 0) (𝓝 hankelConstant) := by
  have he : (fun r : ℝ ↦ hankel0 r - (Real.log r : ℂ)) = fun r ↦ part r / beta := by
    funext r
    rw [hankel0, part, sub_div, mul_div_cancel_left₀ _ beta_ne]
  rw [he]
  exact part_limit.div_const beta

theorem hankel0_near {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ‖hankel0 r - (Real.log r : ℂ) - hankelConstant‖ ≤
      hankelLogBound * (r ^ 2 * (1 + |Real.log r|)) := by
  have he : hankel0 r - (Real.log r : ℂ) - hankelConstant =
      (part r - constant) / beta := by
    rw [hankel0, hankelConstant, part, sub_div, sub_div, mul_div_cancel_left₀ _ beta_ne]
  rw [he, norm_div, hankelLogBound, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (part_sharp hr hr1) (norm_nonneg _)

theorem hankel0D_near {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ‖hankel0D r - (1 : ℂ) / r‖ ≤ hankelLogBound * (r * (1 + |Real.log r|)) := by
  have he : hankel0D r - (1 : ℂ) / r = partD r / beta := by
    rw [hankel0D, partD, sub_div, div_right_comm, div_self beta_ne]
  rw [he, norm_div, hankelLogBound, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (partD_sharp hr hr1) (norm_nonneg _)

end FPW
