import FPW.HankelOrders
import FPW.HankelRadiator
import FPW.BesselJacobi
import FPW.RegularPolar

/-!
# Fourier multipliers of the physical circular single layer

We rotate the layer, identify its outgoing radial mode by its far amplitude,
and then take the exterior limit using continuity of the logarithmic potential.
The measure in this file is normalized Haar measure.
-/

noncomputable section

namespace FPW

open Filter Topology Set MeasureTheory AddCircle
open scoped Real ENNReal ComplexConjugate

local instance : Fact (0 < (2 : ℝ) * π) := ⟨by positivity⟩

namespace GrafCircle
open Hankel

def kernel (r s : ℝ) (t : LogTheta) : ℂ :=
  physicalH0 ‖(r : ℂ) - (s : ℂ) * fourier 1 t‖

def potential (s : ℝ) (n : ℕ) : Field :=
  layerField logCircleMeasure (diskSource 0 s) (fourier (n : ℤ)) physicalH0

def pattern (s : ℝ) (n : ℕ) : Field :=
  layerFar logCircleMeasure (diskSource 0 s) (fourier (n : ℤ)) physicalGamma

private theorem mode_mem (n : ℕ) :
    MemLp (fourier (n : ℤ)) 2 logCircleMeasure := by
  refine (memLp_const (μ := logCircleMeasure) (1 : ℝ)).mono
    (fourier _).continuous.aestronglyMeasurable ?_
  exact Eventually.of_forall fun t => by rw [fourier_apply, Circle.norm_coe, norm_one]

private theorem gamma_eq : physicalGamma = prefactor * (Real.sqrt π : ℂ) := by
  simpa only [farCoeff, pow_zero, one_mul] using (farCoeff_physical 0).symm

theorem potential_radiator {s : ℝ} (hs : 0 < s) (n : ℕ) :
    Radiator 1 (Metric.ball 0 s) (potential s n) (pattern s n) := by
  rw [potential, pattern, gamma_eq, ← order_zero_physical]
  exact const_raw_disk_radiator prefactor 0 hs (mode_mem n)

theorem potential_continuous {s : ℝ} (hs : 0 < s) (n : ℕ) :
    Continuous (potential s n) := by
  rw [potential, ← order_zero_physical]
  exact const_raw_disk_continuous prefactor 0 hs (mode_mem n)

private theorem char_add (m : ℤ) (u t : LogTheta) :
    fourier m (u + t) = fourier m u * fourier m t := by
  rw [fourier_apply, fourier_apply, fourier_apply, smul_add, toCircle_add, Circle.coe_mul]

private theorem char_neg (m : ℤ) (t : LogTheta) :
    fourier m (-t) = fourier (-m) t := by
  rw [fourier_apply, fourier_apply, smul_neg, neg_smul]

private theorem char_real (m : ℤ) (t : ℝ) :
    fourier m (t : LogTheta) = Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I) := by
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [fourier_coe_apply]
  congr 1
  push_cast
  field_simp

theorem rotate (s : ℝ) (n : ℕ) (u : LogTheta) (z : ℂ) :
    potential s n (fourier 1 u * z) = fourier (n : ℤ) u * potential s n z := by
  unfold potential layerField
  rw [← integral_add_left_eq_self _ u, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [diskSource, zero_add, char_add, mul_assoc]
  rw [mul_left_comm (s : ℂ) (fourier 1 u), ← mul_sub, norm_mul,
    fourier_one, Circle.norm_coe, one_mul]

theorem coeff_even (r s : ℝ) (n : ℤ) :
    fourierCoeff (kernel r s) n = fourierCoeff (kernel r s) (-n) := by
  unfold fourierCoeff
  rw [← integral_neg_eq_self _ haarAddCircle]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [smul_eq_mul]
  rw [char_neg, kernel, kernel, char_neg, fourier_neg (n := 1), ← Complex.norm_conj
    ((r : ℂ) - (s : ℂ) * fourier 1 t), map_sub, map_mul,
    Complex.conj_ofReal, Complex.conj_ofReal]

theorem coeff_eq (r s : ℝ) (n : ℤ) :
    fourierCoeff (kernel r s) n = potential s n.natAbs (r : ℂ) := by
  have h : fourierCoeff (kernel r s) (-(n.natAbs : ℤ)) =
      potential s n.natAbs (r : ℂ) := by
    simp only [potential, layerField, diskSource, zero_add, fourierCoeff, kernel,
      neg_neg, smul_eq_mul]
  rw [← h]
  rcases le_total n 0 with hn | hn
  · rw [show -(n.natAbs : ℤ) = n by omega]
  · rw [show (n.natAbs : ℤ) = n by omega]
    exact coeff_even r s n


private theorem jacobi (s : ℝ) (n : ℕ) :
    (∫ t, fourier (n : ℤ) t * layerPhase (-((star (1 : ℂ)) * diskSource 0 s t).re)
      ∂logCircleMeasure) =
    waveAngularIntegral (fun t => oscExp t ^ n) (s : ℂ) / ((2 * π : ℝ) : ℂ) := by
  let f : LogTheta → ℂ := fun t => layerPhase (-((star (1 : ℂ)) * diskSource 0 s t).re)
  have he : (∫ t, fourier (n : ℤ) t * f t ∂logCircleMeasure) =
      fourierCoeff f (-(n : ℤ)) := by
    simp only [fourierCoeff, neg_neg, smul_eq_mul]
  rw [he, fourierCoeff_eq_intervalIntegral _ _ 0, zero_add, Complex.real_smul,
    waveAngularIntegral, one_div, Complex.ofReal_inv, div_eq_inv_mul]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [smul_eq_mul, neg_neg, char_real, Int.cast_natCast, mul_assoc, Complex.exp_nat_mul]
  simp only [f, diskSource, zero_add, char_real, Int.cast_one, one_mul, layerPhase,
    planeWave, star_one, star_neg, Complex.star_def, Complex.mul_re, Complex.ofReal_im,
    Complex.ofReal_re, Complex.neg_re, Complex.conj_re, oscExp, zero_mul, mul_zero, sub_zero]
  rw [neg_mul, mul_comm s]

theorem pattern_one {s : ℝ} (hs : 0 < s) (n : ℕ) :
    pattern s n 1 = (besselJ n s : ℂ) * farCoeff n := by
  rw [pattern, layerFar, jacobi, besselMode_jacobi, besselMode,
    Complex.norm_of_nonneg hs.le, Complex.arg_ofReal_of_nonneg hs.le, farCoeff_physical]
  simp only [oscExp, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_pow]
  ring

def axis (v : Field) (r : ℝ) : ℂ := v (r : ℂ)
def axisD (v : Field) (r : ℝ) : ℂ := fderiv ℝ v (r : ℂ) 1

theorem axis_far {v F : Field} (hf : FarExpansion 1 v F) :
    Tendsto (demod (axis v)) atTop (𝓝 (F 1)) := by
  obtain ⟨C, R, _, hR, h⟩ := hf
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [eventually_ge_atTop R, eventually_gt_atTop (C / ε)] with r hr hr'
  have he : demod (axis v) r = farTrace 1 v r 1 := by
    rw [demod, axis, wave, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I, farTrace, Complex.ofReal_one, mul_one, mul_one, mul_comm (r : ℂ)]
  rw [dist_eq_norm, he]
  exact lt_of_le_of_lt (h r hr 1 norm_one)
    ((div_lt_iff₀ (hR.trans_le hr)).mpr (by
      rw [mul_comm]
      exact (div_lt_iff₀ hε).mp hr'))

theorem axisD_far {v F : Field} (hf : FarExpansion 1 v F) (hr : Sommerfeld 1 v) :
    Tendsto (demod (axisD v)) atTop (𝓝 (Complex.I * F 1)) := by
  have h : Tendsto (demod (fun r => axisD v r - Complex.I * axis v r)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨R, _, hh⟩ := hr ε hε
    filter_upwards [eventually_ge_atTop R] with r hr'
    rw [dist_zero_right, demod_norm]
    simpa only [axisD, axis, Complex.ofReal_one, mul_one] using hh r hr' 1 norm_one
  have ht := h.add ((axis_far hf).const_mul Complex.I)
  rw [zero_add] at ht
  refine ht.congr' (Eventually.of_forall fun r => ?_)
  simp only [demod]
  ring


open RegularFourier

private theorem axis_rotation (s r : ℝ) (n : ℕ) :
    trace (potential s n) r = fun t => weight (-(n : ℤ)) t * axis (potential s n) r := by
  funext t
  have h := rotate s n (t : LogTheta) (r : ℂ)
  rw [char_real, char_real, Int.cast_one, one_mul, mul_comm _ (r : ℂ)] at h
  simpa only [trace, point, oscExp, weight, Int.cast_neg, neg_neg, Complex.ofReal_mul,
    Complex.ofReal_intCast, axis] using h

private theorem angular_mode {v : Field} {D : Set ℂ} (ho : IsOpen D)
    (hv : Helmholtz 1 v D) {r : ℝ} (hs : ∀ t, point r t ∈ D) {n : ℕ}
    (he : trace v r = fun t => weight (-(n : ℤ)) t * axis v r) :
    (r : ℂ) ^ 2 * fderiv ℝ (fderiv ℝ v) (r : ℂ) 1 1 + (r : ℂ) * axisD v r +
      ((r : ℂ) ^ 2 - (n : ℂ) ^ 2) * axis v r = 0 := by
  have hX := hs 0
  have hd := ((hv.1.contDiffAt (ho.mem_nhds hX)).fderiv_right
    (m := 1) (by norm_num)).differentiableAt (by norm_num) |>.hasFDerivAt
  have hess (e : ℂ) : second v e (point r 0) =
      fderiv ℝ (fderiv ℝ v) (point r 0) e e := by
    have h := hd.clm_apply (hasFDerivAt_const e (point r 0))
    unfold second
    rw [h.fderiv]
    simp
  have hH := hv.2 _ hX
  rw [Complex.ofReal_one, one_pow, one_mul, hess, hess, ← hessian_trace_rotation _ 0] at hH
  have hθ : angular v r =
      fun t => (-(Complex.I * ((-(n : ℤ)) : ℂ)) * weight (-(n : ℤ)) t) * axis v r := by
    funext t
    have hd' := ((hv.1.contDiffAt (ho.mem_nhds (hs t))).differentiableAt
      (by norm_num)).hasFDerivAt
    have ht : HasDerivAt (trace v r) (angular v r t) t := by
      refine (hd'.comp_hasDerivAt t (point_angular_deriv r t)).congr_deriv ?_
      rw [map_smul, Complex.real_smul]
      rfl
    rw [he] at ht
    simpa only [Int.cast_neg] using
      ht.unique ((weight_deriv (-(n : ℤ)) t).mul_const (axis v r))
  have h₂ : HasDerivAt (angular v r) (angular₂ v r 0) 0 := by
    have h := hd.comp_hasDerivAt 0 (point_angular_deriv r 0)
    refine ((h.clm_apply (tangent_deriv 0)).const_mul (r : ℂ)).congr_deriv ?_
    unfold angular₂ trace radial₂ radial
    simp only [Function.comp_apply, map_smul, smul_apply, map_neg]
    simp only [Complex.real_smul]
    linear_combination (r : ℂ) ^ 2 * hH
  rw [hθ] at h₂
  have h₃ := h₂.unique (((weight_deriv (-(n : ℤ)) 0).const_mul
    (-(Complex.I * ((-(n : ℤ)) : ℂ)))).mul_const (axis v r))
  simp only [angular₂, trace, radial₂, radial, point, weight, oscExp, Int.cast_neg,
    Int.cast_natCast, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
    axis] at h₃
  unfold axisD axis
  linear_combination -h₃ - ((n : ℂ) ^ 2 * v (r : ℂ)) * Complex.I_sq


theorem axis_ode {s r : ℝ} (hs : 0 < s) (hr : s < r) (n : ℕ) :
    HasDerivAt (axis (potential s n)) (axisD (potential s n) r) r ∧
    HasDerivAt (axisD (potential s n))
      ((-1/r) • axisD (potential s n) r - (1 - (n : ℝ)^2/r^2) • axis (potential s n) r) r := by
  have hp := hs.trans hr
  have hx : ∀ t, point r t ∈ exterior (Metric.ball 0 s) := by
    intro t
    rw [exterior, closure_ball _ hs.ne', Set.mem_compl_iff, Metric.mem_closedBall,
      dist_zero_right, norm_point, abs_of_pos hp]
    exact hr.not_ge
  have hx' := hx 0
  simp only [point, oscExp, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at hx'
  have hv := (potential_radiator hs n).pde
  have ho := exterior_open (Metric.ball (0 : ℂ) s)
  have hc := hv.1.contDiffAt (ho.mem_nhds hx')
  have h₀ : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 r := by
    simpa only [Complex.ofReal_one] using (hasDerivAt_id' r).ofReal_comp
  constructor
  · exact (hc.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt r h₀
  · have hd := (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have h := (hd.hasFDerivAt.comp_hasDerivAt r h₀).clm_apply (hasDerivAt_const r (1 : ℂ))
    refine h.congr_deriv ?_
    have h₂ := angular_mode ho hv hx (axis_rotation s r n)
    simp only [map_zero, add_zero, Complex.real_smul]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hp.ne']
    linear_combination h₂


/-- Outgoing radial uniqueness at a prescribed angular order, with the complex
far amplitude fixing the scalar. This uses no boundary information at zero. -/
theorem eq_order_of_ode {s : ℝ} (hs : 0 < s) {n : ℕ} {u p : ℝ → ℂ} {c : ℂ}
    (h : ∀ r, s < r → HasDerivAt u (p r) r ∧
      HasDerivAt p ((-1/r) • p r - (1 - (n : ℝ)^2/r^2) • u r) r)
    (hu : Tendsto (demod u) atTop (𝓝 (c * farCoeff n)))
    (hp : Tendsto (demod p) atTop (𝓝 (Complex.I * (c * farCoeff n))))
    {x : ℝ} (hx : s < x) :
    u x = c * order n x := by
  let W := fun r : ℝ => (r : ℂ) * (u r * orderD n r - p r * order n r)
  have hW (r : ℝ) (hr : s < r) : HasDerivAt W 0 r := by
    have hpos := hs.trans hr
    have h₁ := (h r hr).1.mul (orderD_hasDerivAt n hpos)
    have h₂ := (h r hr).2.mul (order_hasDerivAt n hpos)
    refine ((hasDerivAt_id' r).ofReal_comp.mul (h₁.sub h₂)).congr_deriv ?_
    simp only [Complex.real_smul, Pi.sub_apply, Pi.mul_apply]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hpos.ne']
    ring
  have hconst {a b : ℝ} (ha : s < a) (hb : s < b) : W a = W b :=
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun r hr => (hW r hr).differentiableAt.differentiableWithinAt)
      (fun r hr => (hW r hr).deriv) ha hb
  have hlim := (hu.mul (orderD_far n)).sub (hp.mul (order_far n))
  rw [show c * farCoeff n * (Complex.I * farCoeff n) -
    Complex.I * (c * farCoeff n) * farCoeff n = 0 by ring] at hlim
  have hzero (y : ℝ) (hy : s < y) : W y = 0 := by
    apply norm_eq_zero.mp
    have ht := hlim.norm
    rw [norm_zero] at ht
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) ht
    filter_upwards [eventually_gt_atTop s] with r hr
    have hpos := (hs.trans hr).le
    rw [hconst hy hr]
    simp only [W, demod]
    rw [show (Real.sqrt r : ℂ) * conj (wave r) * u r *
        ((Real.sqrt r : ℂ) * conj (wave r) * orderD n r) -
        (Real.sqrt r : ℂ) * conj (wave r) * p r *
        ((Real.sqrt r : ℂ) * conj (wave r) * order n r) =
        ((Real.sqrt r : ℂ) * conj (wave r)) ^ 2 *
          (u r * orderD n r - p r * order n r) by ring,
      norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_conj, wave_norm, mul_one,
      Complex.norm_of_nonneg hpos, Complex.norm_of_nonneg (Real.sqrt_nonneg r),
      Real.sq_sqrt hpos]
  let q := fun r => u r / order n r
  have hq (r : ℝ) (hr : s < r) : HasDerivAt q 0 r := by
    have hr' := hs.trans hr
    have hz := (mul_eq_zero.mp (hzero r hr)).resolve_left (Complex.ofReal_ne_zero.mpr hr'.ne')
    refine ((h r hr).1.div (order_hasDerivAt n hr') (nicholsonFormula.ne_zero n hr')).congr_deriv ?_
    rw [sub_eq_zero.mp hz, sub_self, zero_div]
  have he (r : ℝ) (hr : s < r) : q x = q r :=
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun a ha => (hq a ha).differentiableAt.differentiableWithinAt)
      (fun a ha => (hq a ha).deriv) hx hr
  have hl : Tendsto (demod u) atTop (𝓝 (q x * farCoeff n)) := by
    refine ((order_far n).const_mul (q x)).congr' ?_
    filter_upwards [eventually_gt_atTop s] with r hr
    have hr' := nicholsonFormula.ne_zero n (hs.trans hr)
    rw [he r hr]
    simp only [demod, q]
    field_simp
  have hne : farCoeff n ≠ 0 := norm_pos_iff.mp (by rw [farCoeff_norm]; positivity)
  have : u x / order n x = c := mul_right_cancel₀ hne (tendsto_nhds_unique hl hu)
  exact (div_eq_iff (nicholsonFormula.ne_zero n (hs.trans hx))).mp this


theorem potential_axis_strict {s r : ℝ} (hs : 0 < s) (hr : s < r) (n : ℕ) :
    potential s n (r : ℂ) = (besselJ n s : ℂ) * order n r := by
  have h := potential_radiator hs n
  have h₀ := axis_far h.far
  have h₁ := axisD_far h.far h.rad
  rw [pattern_one hs] at h₀ h₁
  exact eq_order_of_ode hs (fun _ hr' => axis_ode hs hr' n) h₀ h₁ hr

theorem potential_axis {s r : ℝ} (hs : 0 < s) (hr : s ≤ r) (n : ℕ) :
    potential s n (r : ℂ) = (besselJ n s : ℂ) * order n r := by
  rcases hr.eq_or_lt with h | h
  · subst r
    have hl : ContinuousAt (fun x : ℝ => potential s n (x : ℂ)) s :=
      ((potential_continuous hs n).comp Complex.continuous_ofReal).continuousAt
    have hr := (order_hasDerivAt n hs).continuousAt.const_mul (besselJ n s : ℂ)
    refine tendsto_nhds_unique
      (hl.continuousWithinAt (s := Ioi s) |>.tendsto)
      ((hr.continuousWithinAt (s := Ioi s)).tendsto.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (potential_axis_strict hs hx n).symm
  · exact potential_axis_strict hs h n

end GrafCircle

/-- Graf's identity with physical normalization and probability Haar measure.
The case of equal radii is included, even for the kernel's logarithmic singularity. -/
theorem grafCircle (n : ℤ) {r s : ℝ} (hs : 0 < s) (hr : s ≤ r) :
    fourierCoeff (fun t : LogTheta =>
      physicalH0 ‖(r : ℂ) - (s : ℂ) * fourier 1 t‖) n =
    (besselJ n.natAbs s : ℂ) * Hankel.order n.natAbs r :=
  (GrafCircle.coeff_eq r s n).trans (GrafCircle.potential_axis hs hr _)


/-- Evaluation on a complete observation circle for the density of order n.
The sensor and source angles use the same positive orientation. -/
theorem grafCircle_integral (n : ℤ) {r s : ℝ} (hs : 0 < s) (hr : s ≤ r)
    (u : LogTheta) :
    (∫ t, fourier n t * physicalH0
      ‖(r : ℂ) * fourier 1 u - (s : ℂ) * fourier 1 t‖ ∂logCircleMeasure) =
    fourier n u * ((besselJ n.natAbs s : ℂ) * Hankel.order n.natAbs r) := by
  rw [← grafCircle n hs hr]
  change _ = fourier n u * fourierCoeff (GrafCircle.kernel r s) n
  rw [GrafCircle.coeff_even r s n, fourierCoeff, ← integral_const_mul,
    ← integral_add_left_eq_self _ u]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [smul_eq_mul, neg_neg, GrafCircle.kernel, GrafCircle.char_add, mul_assoc]
  rw [mul_left_comm (s : ℂ) (fourier 1 u), mul_comm (r : ℂ), ← mul_sub,
    norm_mul, fourier_one, Circle.norm_coe, one_mul]


theorem GrafCircle.kernel_memLp (r : ℝ) {s : ℝ} (hs : 0 < s) :
    MemLp (GrafCircle.kernel r s) 2 logCircleMeasure := by
  unfold GrafCircle.kernel
  simpa only [← Hankel.order_zero_physical, Hankel.order_zero,
    diskSource, zero_add] using
    (raw_disk_memLp (r : ℂ) 0 hs).const_mul Hankel.prefactor

theorem grafCircle_norm (r s : ℝ) (u t : LogTheta) :
    ‖(r : ℂ) * fourier 1 u - (s : ℂ) * fourier 1 t‖ =
    ‖(r : ℂ) - (s : ℂ) * fourier 1 (u - t)‖ := by
  have he : fourier 1 u * fourier 1 (t - u) = fourier 1 t := by
    rw [← GrafCircle.char_add, add_comm, sub_add_cancel]
  calc
    _ = ‖fourier 1 u * ((r : ℂ) - (s : ℂ) * fourier 1 (t - u))‖ := by
      rw [mul_sub, mul_left_comm (fourier 1 u) (s : ℂ), he, mul_comm (r : ℂ)]
    _ = ‖(r : ℂ) - (s : ℂ) * fourier 1 (t - u)‖ := by
      rw [norm_mul, fourier_one, Circle.norm_coe, one_mul]
    _ = _ := by
      rw [← neg_sub u t, GrafCircle.char_neg, fourier_neg, ← Complex.norm_conj
        ((r : ℂ) - (s : ℂ) * fourier 1 (u - t)), map_sub (starRingEnd ℂ), map_mul (starRingEnd ℂ),
        Complex.conj_ofReal, Complex.conj_ofReal]

/-- The full circular single layer is diagonalized on arbitrary integrable
densities. At equal radii the convolution identity is a Haar integral identity,
so the value assigned at the logarithmic singularity is immaterial. -/
theorem grafCircle_layer (n : ℤ) {r s : ℝ} (hs : 0 < s) (hr : s ≤ r)
    {f : LogTheta → ℂ} (hf : Integrable f logCircleMeasure) :
    fourierCoeff (fun u : LogTheta => ∫ t, f t * physicalH0
      ‖(r : ℂ) * fourier 1 u - (s : ℂ) * fourier 1 t‖ ∂logCircleMeasure) n =
    fourierCoeff f n * ((besselJ n.natAbs s : ℂ) * Hankel.order n.natAbs r) := by
  rw [← grafCircle n hs hr]
  have hk := (GrafCircle.kernel_memLp r hs).integrable (by norm_num)
  have h := integral_convolution (ContinuousLinearMap.mul ℂ ℂ)
    (hf.fourier_smul (-n)) (hk.fourier_smul (-n))
  refine Eq.trans ?_ h
  unfold fourierCoeff
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [smul_eq_mul, ← integral_const_mul, convolution_def]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have he : fourier (-n) t * fourier (-n) (u - t) = fourier (-n) u := by
    rw [← GrafCircle.char_add, add_comm, sub_add_cancel]
  dsimp only
  rw [ContinuousLinearMap.mul_apply', smul_eq_mul, smul_eq_mul, ← he,
    grafCircle_norm, GrafCircle.kernel]
  ring

/-- The same result on circles translated by a common center, in the
project's layerField and diskSource notation. -/
theorem grafCircle_diskSource (n : ℤ) {r s : ℝ} (hs : 0 < s) (hr : s ≤ r) (c : ℂ)
    {f : LogTheta → ℂ} (hf : Integrable f logCircleMeasure) :
    fourierCoeff (fun u => layerField logCircleMeasure (diskSource c s) f physicalH0
      (diskSource c r u)) n =
    fourierCoeff f n * ((besselJ n.natAbs s : ℂ) * Hankel.order n.natAbs r) := by
  simpa only [layerField, diskSource, add_sub_add_left_eq_sub] using
    grafCircle_layer n hs hr hf

end FPW

