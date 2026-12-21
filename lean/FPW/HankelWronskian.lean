import FPW.HankelODE
import FPW.BesselJ

/-!
# Nonvanishing radial Wronskians

The explicit outgoing estimates at radius one give a positive current.
This fixes the sign for all positive radii and excludes a vanishing
logarithmic coefficient in the Wronskian with the regular solution.
-/

open Filter Complex
open scoped Real Topology ComplexConjugate

noncomputable section
namespace FPW.Hankel

def flux (r : ℝ) : ℂ := r * rawD r

def wr (r : ℝ) : ℂ := conj (raw r) * flux r - raw r * conj (flux r)

def regularWr (r : ℝ) : ℂ :=
  (besselJ0 r : ℂ) * flux r + ((r * besselJ1 r : ℝ) : ℂ) * raw r

def beta : ℂ := regularWr 1

private theorem constant_pos {f : ℝ → ℂ}
    (h : ∀ r, 0 < r → HasDerivAt f 0 r) {r : ℝ} (hr : 0 < r) : f r = f 1 :=
  (isOpen_Ioi (a := (0 : ℝ))).is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun x hx ↦ (h x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (h x hx).deriv) hr (show (0 : ℝ) < 1 from zero_lt_one)

theorem flux_hasDerivAt {r : ℝ} (hr : 0 < r) :
    HasDerivAt flux (-(r : ℂ) * raw r) r := by
  unfold flux
  convert! (hasDerivAt_id' r).ofReal_comp.mul (rawD_hasDerivAt hr) using 1
  rw [Complex.ofReal_one, one_mul, add_comm, neg_mul]
  exact (eq_neg_of_add_eq_zero_left (raw_ode hr)).symm

private theorem conj_deriv {f : ℝ → ℂ} {x : ℝ} {a : ℂ} (hf : HasDerivAt f a x) :
    HasDerivAt (fun t ↦ conj (f t)) (conj a) x :=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hf

theorem wr_const {r : ℝ} (hr : 0 < r) : wr r = wr 1 := by
  apply constant_pos _ hr
  intro t ht
  have hf := flux_hasDerivAt ht
  have hd := raw_hasDerivAt ht
  unfold wr
  convert! ((conj_deriv hd).mul hf).sub (hd.mul (conj_deriv hf)) using 1
  simp only [flux, map_neg, map_mul, Complex.conj_ofReal]
  ring

theorem regularWr_eq {r : ℝ} (hr : 0 < r) : regularWr r = beta := by
  unfold beta
  apply constant_pos _ hr
  intro t ht
  have hJ : HasDerivAt (fun x ↦ x * besselJ1 x) (t * besselJ0 t) t := by
    convert! (hasDerivAt_id' t).mul (hasDerivAt_besselJ1 ht.ne') using 1
    field_simp [ht.ne']
    ring
  unfold regularWr
  convert! ((hasDerivAt_besselJ0 t).ofReal_comp.mul (flux_hasDerivAt ht)).add
    (hJ.ofReal_comp.mul (raw_hasDerivAt ht)) using 1
  unfold flux
  push_cast
  ring

theorem raw_current_one : 0 < (conj (raw 1) * rawD 1).im := by
  have hG : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  have hrad := raw_radiation (r := 1) zero_lt_one
  have hl := (norm_sub_norm_le
    (wave 1 * ((Real.sqrt π / Real.sqrt 1 : ℝ) : ℂ)) (raw 1))
  rw [norm_sub_rev] at hl
  have hlow := hl.trans (raw_far zero_lt_one)
  rw [norm_mul, wave_norm, one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Real.sqrt_one, div_one] at hlow
  rw [Real.sqrt_one, div_one] at hrad
  have hgap : ‖rawD 1 - I * raw 1‖ < ‖raw 1‖ := by linarith only [hrad, hlow, hG]
  have hpos := lt_of_le_of_lt (norm_nonneg _) hgap
  have h := Complex.im_le_norm (conj (raw 1) * (I * raw 1 - rawD 1))
  rw [norm_mul, Complex.norm_conj, norm_sub_rev] at h
  have heq : (conj (raw 1) * (I * raw 1 - rawD 1)).im =
      ‖raw 1‖ ^ 2 - (conj (raw 1) * rawD 1).im := by
    rw [mul_sub, show conj (raw 1) * (I * raw 1) = I * (raw 1 * conj (raw 1)) by ring,
      Complex.mul_conj, Complex.sub_im, Complex.sq_norm]
    simp
  rw [heq] at h
  linarith only [h, mul_lt_mul_of_pos_left hgap hpos]

theorem wr_ne {r : ℝ} (hr : 0 < r) : wr r ≠ 0 := by
  rw [wr_const hr]
  intro h
  have hh := congrArg Complex.im h
  have he : raw 1 * conj (flux 1) = conj (conj (raw 1) * flux 1) := by simp
  rw [wr, he, Complex.sub_im, Complex.conj_im, flux, Complex.ofReal_one, one_mul,
    Complex.zero_im] at hh
  linarith only [hh, raw_current_one]

theorem beta_ne : beta ≠ 0 := by
  let r : ℝ := 1 / 2
  have hr : 0 < r := by unfold r; positivity
  have hj : besselJ0 r ≠ 0 := by
    have h := (abs_le.mp (abs_besselJ0_sub_one_le r)).1
    unfold r at h ⊢
    linarith only [h]
  have he : (besselJ0 r : ℂ) * wr r =
      conj (raw r) * regularWr r - raw r * conj (regularWr r) := by
    simp only [wr, regularWr, map_add, map_mul, Complex.conj_ofReal]
    ring
  intro h
  rw [regularWr_eq hr, h, map_zero, mul_zero, mul_zero, sub_zero] at he
  exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr hj) (wr_ne hr)) he

end FPW.Hankel
