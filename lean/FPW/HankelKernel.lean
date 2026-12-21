import FPW.Prelude
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# A Gaussian integral for the outgoing radial solution

The amplitude (1 + i s / 2)^(-1/2) uses the principal branch, evaluated
entirely in the right half-plane. Its Lipschitz estimate controls the
far-field remainder after putting s = t².
-/

open MeasureTheory Filter Complex
open scoped Real Topology

noncomputable section
namespace FPW.Hankel

def z (s : ℝ) : ℂ := 1 + (s : ℂ) * I / 2

def amp (s : ℝ) : ℂ := z s ^ ((↑(-(1 / 2 : ℝ))) : ℂ)

theorem z_re (s : ℝ) : (z s).re = 1 := by
  simp [z, div_eq_mul_inv]

theorem z_norm (s : ℝ) : 1 ≤ ‖z s‖ :=
  (z_re s).symm.le.trans (Complex.re_le_norm _)

theorem z_ne (s : ℝ) : z s ≠ 0 := by
  intro h
  have h₀ := z_re s
  rw [h, Complex.zero_re] at h₀
  exact zero_ne_one h₀

theorem amp_norm (s : ℝ) : ‖amp s‖ ≤ 1 := by
  rw [amp, Complex.norm_cpow_real]
  exact Real.rpow_le_one_of_one_le_of_nonpos (z_norm s) (by linarith)

theorem amp_zero : amp 0 = 1 := by simp [amp, z]

theorem amp_hasDerivAt (s : ℝ) :
    HasDerivAt amp ((-I / 4) * amp s / z s) s := by
  have hz : HasDerivAt (fun w : ℂ ↦ 1 + w * I / 2) (I / 2) (s : ℂ) := by
    simpa using ((((hasDerivAt_id' (s : ℂ)).mul_const I).div_const 2).const_add 1)
  have hslit : z s ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (.inl (by rw [z_re]; exact zero_lt_one))
  have hd := (hz.cpow_const (c := (↑(-(1 / 2 : ℝ)) : ℂ)) hslit).comp_ofReal
  change HasDerivAt amp ((↑(-(1 / 2 : ℝ)) : ℂ) *
    z s ^ ((↑(-(1 / 2 : ℝ)) : ℂ) - 1) * (I / 2)) s at hd
  rw [Complex.cpow_sub _ _ (z_ne s), Complex.cpow_one] at hd
  unfold amp at hd ⊢
  convert! hd using 1
  push_cast
  ring

theorem continuous_amp : Continuous amp :=
  continuous_iff_continuousAt.mpr fun s ↦ (amp_hasDerivAt s).continuousAt

theorem z_amp_hasDerivAt (s : ℝ) :
    HasDerivAt (fun w ↦ z w * amp w) (I / 4 * amp s) s := by
  have hz : HasDerivAt z (I / 2) s := by
    unfold z
    simpa using (((((hasDerivAt_id' s).ofReal_comp).mul_const I).div_const 2).const_add 1)
  convert! hz.mul (amp_hasDerivAt s) using 1
  field_simp [z_ne s]
  ring

theorem amp_sub_one (s : ℝ) (hs : 0 ≤ s) : ‖amp s - 1‖ ≤ s / 4 := by
  have hd (t : ℝ) : ‖deriv amp t‖ ≤ 1 / 4 := by
    rw [(amp_hasDerivAt t).deriv, norm_div, norm_mul, norm_div, norm_neg,
      Complex.norm_I, Complex.norm_ofNat]
    apply (div_le_self (by positivity) (z_norm t)).trans
    exact mul_le_of_le_one_right (by positivity) (amp_norm t)
  have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ ↦ (amp_hasDerivAt t).differentiableAt) (fun t _ ↦ hd t)
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ s)
  rw [amp_zero, sub_zero, Real.norm_of_nonneg hs] at h
  exact h.trans_eq (by ring)

def gauss (n : ℕ) (r t : ℝ) : ℝ := (t ^ 2) ^ n * Real.exp (-r * t ^ 2)

def kernel (n : ℕ) (r t : ℝ) : ℂ := (gauss n r t : ℂ) * amp (t ^ 2)

def moment (n : ℕ) (r : ℝ) : ℂ := ∫ t : ℝ, kernel n r t

theorem gauss_nonneg (n : ℕ) (r t : ℝ) : 0 ≤ gauss n r t := by
  unfold gauss
  positivity

theorem gauss_integrable (n : ℕ) {r : ℝ} (hr : 0 < r) : Integrable (gauss n r) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq hr
    (show (-1 : ℝ) < ((2 * n : ℕ) : ℝ) by
      exact lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _))
  unfold gauss
  simpa only [Real.rpow_natCast, pow_mul] using h

theorem kernel_continuous (n : ℕ) (r : ℝ) : Continuous (kernel n r) := by
  have h : Continuous (fun t : ℝ ↦ amp (t ^ 2)) :=
    continuous_amp.comp (continuous_id'.pow 2)
  unfold kernel gauss
  exact Continuous.mul (by fun_prop) h

theorem kernel_norm (n : ℕ) (r t : ℝ) : ‖kernel n r t‖ ≤ gauss n r t := by
  rw [kernel, norm_mul, Complex.norm_real, Real.norm_of_nonneg (gauss_nonneg _ _ _)]
  exact mul_le_of_le_one_right (gauss_nonneg _ _ _) (amp_norm _)

theorem kernel_integrable (n : ℕ) {r : ℝ} (hr : 0 < r) : Integrable (kernel n r) :=
  (gauss_integrable n hr).mono' (kernel_continuous n r).aestronglyMeasurable
    (Eventually.of_forall (kernel_norm n r))

theorem kernel_hasDerivAt (n : ℕ) (r t : ℝ) :
    HasDerivAt (fun x ↦ kernel n x t) (-kernel (n+1) r t) r := by
  have h : HasDerivAt (fun x ↦ gauss n x t) (-gauss (n+1) r t) r := by
    unfold gauss
    convert! ((((hasDerivAt_id' r).neg.mul_const (t ^ 2)).exp).const_mul
      ((t ^ 2) ^ n)) using 1
    simp only [pow_succ, Pi.neg_apply]
    ring
  simpa only [kernel, Complex.ofReal_neg, neg_mul] using (h.ofReal_comp.mul_const (amp (t ^ 2)))

theorem moment_hasDerivAt (n : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (moment n) (-moment (n+1) r) r := by
  have hdom : ∀ᵐ t : ℝ, ∀ x ∈ Set.Ioi (r / 2), ‖-kernel (n+1) x t‖ ≤ gauss (n+1) (r / 2) t := by
    apply Eventually.of_forall
    intro t x hx
    rw [norm_neg]
    apply (kernel_norm _ _ _).trans
    unfold gauss
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (le_of_lt hx)) (sq_nonneg t))) (by positivity)
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := kernel n) (F' := fun x t ↦ -kernel (n+1) x t)
    (Ioi_mem_nhds (half_lt_self hr))
    (Eventually.of_forall fun x ↦ (kernel_continuous n x).aestronglyMeasurable)
    (kernel_integrable n hr) (kernel_integrable (n+1) hr).neg.aestronglyMeasurable hdom
    (gauss_integrable (n+1) (half_pos hr))
    (Eventually.of_forall fun t x _ ↦ kernel_hasDerivAt n x t)
  unfold moment
  simpa only [integral_neg] using hd.2

end FPW.Hankel
