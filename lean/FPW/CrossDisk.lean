import FPW.CircleSelf
import FPW.HankelPhysical
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
The off-diagonal error in the physical single-layer operator on a finite
ring of disks. Both domain and target use the normalized angular measure.
-/
noncomputable section
namespace FPW.CrossDisk

open CircleSelf MeasureTheory AddCircle Set Filter
open scoped Real Topology ENNReal

local instance : Fact (0 < (2 : ℝ) * π) := ⟨by positivity⟩

/-! A quantitative angular trace lemma via L² difference quotients. -/

private def shiftDiff (f : LogTheta → ℂ) (h : ℝ) (t : LogTheta) : ℂ :=
  f (t - (h : LogTheta)) - f t

private theorem shiftDiff_cont {f : LogTheta → ℂ} (hf : Continuous f) (h : ℝ) :
    Continuous (shiftDiff f h) :=
  (hf.comp (continuous_id.sub continuous_const)).sub hf

private theorem shiftDiff_mem {f : LogTheta → ℂ} (hf : Continuous f) (h : ℝ) :
    MemLp (shiftDiff f h) 2 logCircleMeasure :=
  (shiftDiff_cont hf h).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem shiftDiff_coeff {f : LogTheta → ℂ} (hf : Continuous f) (h : ℝ) (n : ℤ) :
    fourierCoeff (shiftDiff f h) n =
      (fourier (-n) (h : LogTheta) - 1) * fourierCoeff f n := by
  have hi : Integrable f logCircleMeasure :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun t => f (t - (h : LogTheta))) logCircleMeasure :=
    (hf.comp (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold fourierCoeff shiftDiff
  simp_rw [smul_sub]
  rw [integral_sub (hj.fourier_smul (-n)) (hi.fourier_smul (-n)), sub_mul, one_mul]
  congr 1
  rw [← integral_const_mul]
  rw [← integral_add_right_eq_self (μ := logCircleMeasure)
    (fun t => fourier (-n) t • f (t - (h : LogTheta))) (h : LogTheta)]
  apply integral_congr_ae
  filter_upwards with t
  have he : fourier (-n) (t + (h : LogTheta)) =
      fourier (-n) t * fourier (-n) (h : LogTheta) := by
    rw [fourier_apply, fourier_apply, fourier_apply, smul_add, toCircle_add, Circle.coe_mul]
  rw [add_sub_cancel_right, he, smul_eq_mul, smul_eq_mul]
  ring

theorem fourier_real_arg (n : ℤ) (h : ℝ) :
    fourier n (h : LogTheta) = Complex.exp (Complex.I * (n:ℂ) * (h:ℂ)) := by
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [fourier_coe_apply]
  congr 1
  push_cast
  field_simp

private theorem fourier_quot_limit (n : ℤ) :
    Tendsto (fun h : ℝ => (h:ℂ)⁻¹ * (fourier n (h : LogTheta) - 1))
      (𝓝[≠] 0) (𝓝 (Complex.I * (n:ℂ))) := by
  have hd : HasDerivAt (fun h : ℝ => Complex.exp (Complex.I * (n:ℂ) * (h:ℂ)))
      (Complex.I * (n:ℂ)) 0 := by
    convert! ((hasDerivAt_id' (0:ℝ)).ofReal_comp.const_mul (Complex.I * (n:ℂ))).cexp using 1
    simp
  simpa only [fourier_real_arg, zero_add, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    Complex.real_smul, Complex.ofReal_inv] using hd.tendsto_slope_zero

private def diffSeq {f : LogTheta → ℂ} (hf : Continuous f) (h : ℝ) : LogCircleSeq :=
  (h:ℂ)⁻¹ • fourierBasis.repr ((shiftDiff_mem hf h).toLp (shiftDiff f h))

private theorem diffSeq_limit {f : LogTheta → ℂ} (hf : Continuous f) :
    Tendsto (fun h : ℝ => ((diffSeq hf h : LogCircleSeq) : ℤ → ℂ)) (𝓝[≠] 0)
      (𝓝 (fun n => Complex.I * ((-n:ℤ):ℂ) * fourierCoeff f n)) := by
  apply tendsto_pi_nhds.mpr
  intro n
  apply ((fourier_quot_limit (-n)).mul_const (fourierCoeff f n)).congr'
  filter_upwards with h
  rw [diffSeq, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, fourierBasis_repr,
    fourierCoeff_congr_ae (shiftDiff_mem hf h).coeFn_toLp, shiftDiff_coeff hf]
  ring

private theorem diffSeq_bound {f : LogTheta → ℂ} (hf : Continuous f)
    {K : ℝ} (hK : 0 ≤ K)
    (hs : ∀ t : LogTheta, ∀ h : ℝ, ‖f t - f (t + (h : LogTheta))‖ ≤ K * ‖h‖) (h : ℝ) :
    ‖diffSeq hf h‖ ≤ K := by
  rw [diffSeq, norm_smul, LinearIsometryEquiv.norm_map, norm_inv, Complex.norm_real]
  by_cases hh : h = 0
  · simpa [hh] using hK
  have hp : 0 < ‖h‖ := norm_pos_iff.mpr hh
  rw [inv_mul_le_iff₀ hp, mul_comm ‖h‖]
  have hb : ∀ᵐ t ∂logCircleMeasure, ‖(shiftDiff_mem hf h).toLp (shiftDiff f h) t‖ ≤ K*‖h‖ := by
    filter_upwards [(shiftDiff_mem hf h).coeFn_toLp] with t ht
    rw [ht, shiftDiff]
    simpa only [sub_add_cancel] using hs (t - (h : LogTheta)) h
  have hu := Lp.norm_le_of_ae_bound (mul_nonneg hK hp.le) hb
  simpa [measureUnivNNReal] using hu

private theorem shift_gradient {f : LogTheta → ℂ} (hf : Continuous f)
    {K : ℝ} (hK : 0 ≤ K)
    (hs : ∀ t : LogTheta, ∀ h : ℝ, ‖f t - f (t + (h : LogTheta))‖ ≤ K * ‖h‖)
    (g : LogCircleL2) (hg : (g : LogTheta → ℂ) =ᵐ[logCircleMeasure] f) :
    ∃ v : LogCircleSeq, (∀ n, v n = logCircleWeighted g n) ∧ ‖v‖ ≤ K := by
  have hsum := lp.sum_rpow_le_of_tendsto (F := diffSeq hf) (by norm_num)
    (Eventually.of_forall (diffSeq_bound hf hK hs)) (diffSeq_limit hf)
  have he (n : ℤ) : ‖logCircleWeighted g n‖ =
      ‖Complex.I * ((-n:ℤ):ℂ) * fourierCoeff f n‖ := by
    rw [logCircleWeighted, fourierCoeff_congr_ae hg, norm_mul, norm_mul, norm_mul,
      Complex.norm_I, one_mul, Complex.norm_natCast, Complex.norm_intCast, Int.cast_neg,
      abs_neg, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hu : ∀ s : Finset ℤ, ∑ n ∈ s, ‖logCircleWeighted g n‖ ^ (2:ℝ≥0∞).toReal
      ≤ K ^ (2:ℝ≥0∞).toReal := by
    intro s
    simp_rw [he]
    exact hsum s
  refine ⟨⟨logCircleWeighted g, memℓp_gen' hu⟩, fun _ => rfl, ?_⟩
  exact lp.norm_le_of_forall_sum_le (by norm_num) hK hu

/-- Every continuous datum with this angular difference bound has a trace
in exactly the split mean × homogeneous Sobolev norm used for the self layer. -/
theorem trace_lift {f : LogTheta → ℂ} (hf : Continuous f)
    {K : ℝ} (hK : 0 ≤ K) (hu : ∀ t, ‖f t‖ ≤ K)
    (hs : ∀ t : LogTheta, ∀ h : ℝ, ‖f t - f (t + (h : LogTheta))‖ ≤ K * ‖h‖) :
    ∃ q : Trace, trace q =ᵐ[logCircleMeasure] f ∧ ‖q‖ ≤ K := by
  let c := ∫ t, f t ∂logCircleMeasure
  let f₀ := fun t => f t - c
  have hc : ‖c‖ ≤ K := by
    have hb := norm_integral_le_of_norm_le_const (μ := logCircleMeasure)
      (Eventually.of_forall hu)
    simpa only [probReal_univ, mul_one] using hb
  have hf₀ : Continuous f₀ := hf.sub continuous_const
  have hm : MemLp f₀ 2 logCircleMeasure :=
    hf₀.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let g := hm.toLp f₀
  have hg : (g : LogTheta → ℂ) =ᵐ[logCircleMeasure] f₀ := hm.coeFn_toLp
  have hmean : fourierCoeff g 0 = 0 := by
    rw [fourierCoeff_congr_ae hg]
    simp only [fourierCoeff, neg_zero, fourier_zero, one_smul, f₀]
    rw [integral_sub (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const _), integral_const, probReal_univ, one_smul]
    exact sub_self _
  obtain ⟨v, hv, hvK⟩ := shift_gradient hf₀ hK
    (fun t h => by simpa only [f₀, sub_sub_sub_cancel_right] using hs t h) g hg
  let q : Trace := (c, ⟨(g,v), hmean,hv⟩)
  refine ⟨q, ?_, ?_⟩
  · filter_upwards [hg] with t ht
    change c + g t = f t
    rw [ht]
    exact add_sub_cancel _ _
  · rw [Prod.norm_def, logCircleTrace_norm]
    exact max_le hc hvK

theorem trace_mean (q : Trace) : (∫ t, trace q t ∂logCircleMeasure) = q.1 := by
  have h := (logCircleTrace_data q.2).1
  simp only [fourierCoeff, neg_zero, fourier_zero, one_smul] at h
  unfold trace
  rw [integral_add (integrable_const _) ((Lp.memLp q.2.val.1).integrable (by norm_num)),
    h, add_zero, integral_const, probReal_univ, one_smul]

theorem trace_ext_ae {q r : Trace} (h : trace q =ᵐ[logCircleMeasure] trace r) : q = r := by
  have hm := integral_congr_ae h
  rw [trace_mean, trace_mean] at hm
  refine Prod.ext hm (logCircleTrace_ext (Lp.ext ?_))
  filter_upwards [h] with t ht
  rw [trace, trace, hm] at ht
  exact add_left_cancel ht

theorem trace_add_ae (q r : Trace) :
    trace (q+r) =ᵐ[logCircleMeasure] fun t => trace q t + trace r t := by
  filter_upwards [Lp.coeFn_add q.2.val.1 r.2.val.1] with t ht
  change q.1 + r.1 + (q.2.val.1 + r.2.val.1 : LogCircleL2) t = _
  rw [ht, Pi.add_apply, trace, trace]
  abel

theorem trace_smul_ae (c : ℂ) (q : Trace) :
    trace (c • q) =ᵐ[logCircleMeasure] fun t => c * trace q t := by
  filter_upwards [Lp.coeFn_smul c q.2.val.1] with t ht
  change c * q.1 + (c • q.2.val.1 : LogCircleL2) t = _
  rw [ht, Pi.smul_apply, smul_eq_mul, trace, mul_add]

theorem density_add_ae (p q : Density) :
    density (p+q) =ᵐ[logCircleMeasure] fun t => density p t + density q t := by
  filter_upwards [Lp.coeFn_add p.2.val q.2.val] with t ht
  change p.1 + q.1 + (p.2.val + q.2.val : LogCircleL2) t = _
  rw [ht, Pi.add_apply, density, density]
  abel

theorem density_smul_ae (c : ℂ) (p : Density) :
    density (c • p) =ᵐ[logCircleMeasure] fun t => c * density p t := by
  filter_upwards [Lp.coeFn_smul c p.2.val] with t ht
  change c * p.1 + (c • p.2.val : LogCircleL2) t = _
  rw [ht, Pi.smul_apply, smul_eq_mul, density, mul_add]

theorem density_L1 (p : Density) :
    (∫ u, ‖density p u‖ ∂logCircleMeasure) ≤ 2 * ‖p‖ := by
  have hm := density_memLp p
  have h := density_norm_le p
  rw [Lp.norm_toLp] at h
  rw [integral_norm_eq_lintegral_enorm hm.aestronglyMeasurable,
    ← eLpNorm_one_eq_lintegral_enorm]
  exact (ENNReal.toReal_mono hm.2.ne
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) hm.aestronglyMeasurable)).trans h

/-! Integral kernels with uniform angular difference bounds. -/

structure KernelBound (k : LogTheta → LogTheta → ℂ) (B : ℝ) : Prop where
  nonneg : 0 ≤ B
  obs : ∀ u, Continuous (fun t => k t u)
  src : ∀ t, Continuous (k t)
  sup : ∀ t u, ‖k t u‖ ≤ B
  shift : ∀ t u, ∀ h : ℝ, ‖k t u - k (t + (h : LogTheta)) u‖ ≤ B * ‖h‖

def evaluate (k : LogTheta → LogTheta → ℂ) (p : Density) (t : LogTheta) : ℂ :=
  ∫ u, k t u * density p u ∂logCircleMeasure

private theorem product_bound {k : LogTheta → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hk : ∀ u, ‖k u‖ ≤ B) (p : Density) :
    ‖∫ u, k u * density p u ∂logCircleMeasure‖ ≤ B * (2 * ‖p‖) := by
  have hi := (density_memLp p).integrable (by norm_num)
  have hb (u : LogTheta) : ‖k u * density p u‖ ≤ B * ‖density p u‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hk u) (norm_nonneg _)
  refine (norm_integral_le_of_norm_le (hi.norm.const_mul B)
    (Eventually.of_forall hb)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (density_L1 p) hB

namespace KernelBound

variable {k : LogTheta → LogTheta → ℂ} {B : ℝ} (hk : KernelBound k B)

include hk in
theorem product_integrable (p : Density) (t : LogTheta) :
    Integrable (fun u => k t u * density p u) logCircleMeasure := by
  have hm := density_memLp p
  refine Integrable.mono' (((hm.integrable (by norm_num)).norm).const_mul B)
    ((hk.src t).aestronglyMeasurable.mul hm.aestronglyMeasurable) ?_
  filter_upwards with u
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hk.sup t u) (norm_nonneg _)

include hk in
theorem evaluate_cont (p : Density) : Continuous (evaluate k p) := by
  refine continuous_of_dominated (F := fun t u => k t u * density p u)
    (fun t => (hk.product_integrable p t).aestronglyMeasurable) ?_
    (((density_memLp p).integrable (by norm_num)).norm.const_mul B) ?_
  · intro t
    filter_upwards with u
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hk.sup t u) (norm_nonneg _)
  · filter_upwards with u
    exact (hk.obs u).mul continuous_const

include hk in
theorem lift_exists (p : Density) : ∃ q : Trace,
    trace q =ᵐ[logCircleMeasure] evaluate k p ∧ ‖q‖ ≤ (2 * B) * ‖p‖ := by
  have hB := hk.nonneg
  refine trace_lift (hk.evaluate_cont p) (by positivity) (fun t => ?_) (fun t h => ?_)
  · exact (product_bound hk.nonneg (hk.sup t) p).trans_eq (by ring)
  · unfold evaluate
    rw [← integral_sub (hk.product_integrable p t) (hk.product_integrable p _)]
    simp_rw [← sub_mul]
    exact (product_bound (mul_nonneg hk.nonneg (norm_nonneg h))
      (fun u => hk.shift t u h) p).trans_eq (by ring)

def lift (p : Density) : Trace := (hk.lift_exists p).choose

theorem lift_ae (p : Density) : trace (hk.lift p) =ᵐ[logCircleMeasure] evaluate k p :=
  (hk.lift_exists p).choose_spec.1

theorem lift_bound (p : Density) : ‖hk.lift p‖ ≤ (2 * B) * ‖p‖ :=
  (hk.lift_exists p).choose_spec.2

def linear : Density →ₗ[ℂ] Trace where
  toFun := hk.lift
  map_add' p q := by
    apply trace_ext_ae
    refine (hk.lift_ae _).trans (EventuallyEq.trans ?_ (trace_add_ae _ _).symm)
    filter_upwards [hk.lift_ae p, hk.lift_ae q] with t hp hq
    rw [hp, hq]
    unfold evaluate
    rw [← integral_add (hk.product_integrable p _) (hk.product_integrable q _)]
    apply integral_congr_ae
    filter_upwards [density_add_ae p q] with u hu
    rw [hu, mul_add]
  map_smul' c p := by
    apply trace_ext_ae
    refine (hk.lift_ae _).trans (EventuallyEq.trans ?_ (trace_smul_ae _ _).symm)
    filter_upwards [hk.lift_ae p] with t hp
    rw [hp]
    unfold evaluate
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [density_smul_ae c p] with u hu
    rw [hu, mul_left_comm]
    rfl

def op : Density →L[ℂ] Trace := hk.linear.mkContinuous (2 * B) hk.lift_bound

theorem op_norm : ‖hk.op‖ ≤ 2 * B :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg zero_le_two hk.nonneg) hk.lift_bound

theorem op_ae (p : Density) : trace (hk.op p) =ᵐ[logCircleMeasure] evaluate k p :=
  hk.lift_ae p

end KernelBound

/-! Uniform geometry on the ring. -/

def point (M : ℝ) {N : ℕ} (i : Fin N) (t : LogTheta) : ℂ :=
  ringCenter i + (microRadius M i : ℂ) * fourier 1 t

theorem point_cont (M : ℝ) {N : ℕ} (i : Fin N) : Continuous (point M i) :=
  continuous_const.add (continuous_const.mul (fourier 1).continuous)

theorem point_dist (M : ℝ) {N : ℕ} (i : Fin N) (t : LogTheta) :
    dist (point M i t) (ringCenter i) = microRadius M i := by
  rw [dist_eq_norm, point, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (microRadius_pos M i).le,
    show ‖fourier 1 t‖ = 1 from Circle.norm_coe _, mul_one]

theorem point_mem (M : ℝ) {N : ℕ} (i : Fin N) (t : LogTheta) :
    point M i t ∈ microClosedDisk M i := Metric.mem_closedBall.mpr (point_dist M i t).le

theorem point_shift (M : ℝ) {N : ℕ} (i : Fin N) (t : LogTheta) (h : ℝ) :
    ‖point M i t - point M i (t + (h : LogTheta))‖ ≤ microRadius M i * ‖h‖ := by
  have he : fourier 1 (t + (h : LogTheta)) = fourier 1 t * fourier 1 (h : LogTheta) := by
    rw [fourier_apply, fourier_apply, fourier_apply, smul_add, toCircle_add, Circle.coe_mul]
  rw [point, point, add_sub_add_left_eq_sub, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (microRadius_pos M i).le]
  apply mul_le_mul_of_nonneg_left _ (microRadius_pos M i).le
  rw [norm_sub_rev, he, ← mul_sub_one, norm_mul,
    show ‖fourier 1 t‖ = 1 from Circle.norm_coe _, one_mul, fourier_real_arg,
    Int.cast_one, mul_one]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

def D : ℝ := 6 * ‖physicalGamma‖

theorem D_pos : 0 < D := mul_pos (by norm_num) (norm_pos_iff.mpr physicalGamma_ne)

def C : ℝ := 4 * D

theorem C_pos : 0 < C := mul_pos (by norm_num) D_pos

theorem radial_deriv_bound {r : ℝ} (hr : 3 / 10 ≤ r) : ‖physicalH0D r‖ ≤ D := by
  have hp : 0 < r := by linarith only [hr]
  have hs : 1/2 ≤ Real.sqrt r :=
    (Real.le_sqrt (by norm_num) hp.le).mpr (by linarith only [hr])
  have ht : 3/10 ≤ 2*r*Real.sqrt r := by
    linarith only [hr, mul_le_mul_of_nonneg_left hs hp.le]
  have hg := norm_nonneg physicalGamma
  have h₁ : ‖physicalH0 r‖ ≤ 2 * ‖physicalGamma‖ := by
    refine (physicalH0_bound hp).trans ((div_le_iff₀ (Real.sqrt_pos.mpr hp)).mpr ?_)
    linarith only [mul_le_mul_of_nonneg_left hs hg]
  have h₂ : ‖physicalH0D r - Complex.I * physicalH0 r‖ ≤ 4 * ‖physicalGamma‖ := by
    refine (physicalH0_radiation hp).trans ((div_le_iff₀ (by positivity)).mpr ?_)
    linarith only [hg, mul_le_mul_of_nonneg_left ht hg]
  calc
    ‖physicalH0D r‖ = ‖(physicalH0D r - Complex.I * physicalH0 r) +
        Complex.I * physicalH0 r‖ := by rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (by
      rw [norm_mul, Complex.norm_I, one_mul, D]
      linarith only [h₁, h₂])

theorem radial_lip {x y : ℝ} (hx : 3 / 10 ≤ x) (hy : 3 / 10 ≤ y) :
    ‖physicalH0 x - physicalH0 y‖ ≤ D * |x-y| := by
  rw [← Real.norm_eq_abs]
  have hp (t : ℝ) (ht : t ∈ Ici (3/10:ℝ)) : 0 < t :=
    lt_of_lt_of_le (by norm_num) ht
  refine (convex_Ici (𝕜 := ℝ) (3/10 : ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hasDerivAt_physicalH0 (hp t ht)).differentiableAt) ?_ hy hx
  intro t ht
  rw [(hasDerivAt_physicalH0 (hp t ht)).deriv]
  exact radial_deriv_bound ht

theorem point_gap {M : ℝ} {N : ℕ} (hs : ∀ j : Fin N, microRadius M j < 1/4)
    {i j : Fin N} (hij : i ≠ j) (t u : LogTheta) :
    3/10 ≤ ‖point M i t - point M j u‖ := by
  rw [← dist_eq_norm]
  exact microClosedDisk_gap hij (hs i) (hs j) (point_mem M i t) (point_mem M j u)

def errorKernel (M : ℝ) {N : ℕ} (i j : Fin N) (t u : LogTheta) : ℂ :=
  physicalH0 ‖point M i t - point M j u‖ - physicalH0 ‖ringCenter i - ringCenter j‖

theorem errorKernel_bound {M : ℝ} (hM : 0 < M) {N : ℕ}
    (hs : ∀ j : Fin N, microRadius M j < 1/4) {i j : Fin N} (hij : i ≠ j) :
    KernelBound (errorKernel M i j) (2 * D * microEnvelope M N) := by
  have hi := microRadius_le_envelope hM i
  have hj := microRadius_le_envelope hM j
  have he := (microRadius_pos M i).trans_le hi
  have hc : ContinuousOn physicalH0 (Ici (3/10:ℝ)) := by
    intro r hr
    exact (hasDerivAt_physicalH0 (lt_of_lt_of_le (by norm_num) hr)).continuousAt.continuousWithinAt
  have hp := point_gap hs hij
  refine ⟨mul_nonneg (mul_nonneg zero_le_two D_pos.le) he.le, ?_, ?_, ?_, ?_⟩
  · intro u
    exact (hc.comp_continuous ((point_cont M i).sub continuous_const).norm
      (fun t => hp t u)).sub continuous_const
  · intro t
    exact (hc.comp_continuous (continuous_const.sub (point_cont M j)).norm
      (fun u => hp t u)).sub continuous_const
  · intro t u
    have hcent : 3/10 ≤ ‖ringCenter i - ringCenter j‖ := by
      rw [← dist_eq_norm]
      linarith only [ringCenter_dist_lower hij]
    refine (radial_lip (hp t u) hcent).trans ?_
    have hv := abs_norm_sub_norm_le (point M i t - point M j u) (ringCenter i - ringCenter j)
    rw [sub_sub_sub_comm] at hv
    have hb := dist_triangle (point M i t - ringCenter i) 0 (point M j u - ringCenter j)
    rw [dist_zero_right, dist_zero_left, ← dist_eq_norm, ← dist_eq_norm, point_dist, point_dist] at hb
    rw [dist_eq_norm] at hb
    refine (mul_le_mul_of_nonneg_left (hv.trans hb) D_pos.le).trans ?_
    linarith only [mul_le_mul_of_nonneg_left (add_le_add hi hj) D_pos.le]
  · intro t u h
    unfold errorKernel
    rw [sub_sub_sub_cancel_right]
    refine (radial_lip (hp t u) (hp _ u)).trans ?_
    have hv := abs_norm_sub_norm_le (point M i t - point M j u)
      (point M i (t+(h:LogTheta)) - point M j u)
    rw [sub_sub_sub_cancel_right] at hv
    refine (mul_le_mul_of_nonneg_left (hv.trans (point_shift M i t h)) D_pos.le).trans ?_
    have hu : microRadius M i ≤ 2 * microEnvelope M N := by linarith only [hi, he]
    linarith only [mul_le_mul_of_nonneg_left hu (mul_nonneg D_pos.le (norm_nonneg h))]

/-! Off-diagonal blocks. The zero branch is a total extension outside the
small, separated ring regime. The actual diagonal is always zero. -/

/-- Subtract the center-to-center monopole before taking the trace. -/
def R (M : ℝ) {N : ℕ} (i j : Fin N) : Density →L[ℂ] Trace := by
  classical
  exact if h : 0 < M ∧ (∀ k : Fin N, microRadius M k < 1/4) ∧ i ≠ j then
    (errorKernel_bound h.1 h.2.1 h.2.2).op
  else 0

@[simp] theorem R_self (M : ℝ) {N : ℕ} (i : Fin N) : R M i i = 0 := by simp [R]

theorem R_eq {M : ℝ} (hM : 0 < M) {N : ℕ}
    (hs : ∀ j : Fin N, microRadius M j < 1/4) {i j : Fin N} (hij : i ≠ j) :
    R M i j = (errorKernel_bound hM hs hij).op := by
  rw [R, dif_pos ⟨hM,hs,hij⟩]

theorem R_bound {M : ℝ} (hM : 0 < M) {N : ℕ}
    (hs : ∀ j : Fin N, microRadius M j < 1/4) (i j : Fin N) :
    ‖R M i j‖ ≤ C * microEnvelope M N := by
  by_cases hij : i = j
  · subst j
    rw [R_self]
    have hu := mul_nonneg C_pos.le ((microRadius_pos M i).trans_le (microRadius_le_envelope hM i)).le
    refine ContinuousLinearMap.opNorm_le_bound _ hu (fun p => ?_)
    change ‖(0 : Trace)‖ ≤ _
    exact (show ‖(0 : Trace)‖ = 0 from _root_.norm_zero).le.trans
      (mul_nonneg hu (norm_nonneg p))
  rw [R_eq hM hs hij]
  exact (errorKernel_bound hM hs hij).op_norm.trans_eq (by unfold C; ring)

theorem R_kernel_ae {M : ℝ} (hM : 0 < M) {N : ℕ}
    (hs : ∀ j : Fin N, microRadius M j < 1/4) {i j : Fin N} (hij : i ≠ j)
    (p : Density) : trace (R M i j p) =ᵐ[logCircleMeasure] evaluate (errorKernel M i j) p := by
  rw [R_eq hM hs hij]
  exact (errorKernel_bound hM hs hij).op_ae p

theorem R_ae {M : ℝ} (hM : 0 < M) {N : ℕ}
    (hs : ∀ j : Fin N, microRadius M j < 1/4) {i j : Fin N} (hij : i ≠ j) (p : Density) :
    ∀ᵐ t ∂logCircleMeasure, trace (R M i j p) t =
      (∫ u, physicalH0 ‖point M i t - point M j u‖ * density p u ∂logCircleMeasure) -
        physicalH0 ‖ringCenter i - ringCenter j‖ * p.1 := by
  filter_upwards [R_kernel_ae hM hs hij p] with t ht
  rw [ht]
  have hi := (errorKernel_bound hM hs hij).product_integrable p t
  have hc := ((density_memLp p).integrable (by norm_num)).const_mul
    (physicalH0 ‖ringCenter i - ringCenter j‖)
  have he (u : LogTheta) : physicalH0 ‖point M i t - point M j u‖ * density p u =
      errorKernel M i j t u * density p u + physicalH0 ‖ringCenter i - ringCenter j‖ * density p u := by
    rw [errorKernel, sub_mul, sub_add_cancel]
  simp_rw [he]
  rw [integral_add hi hc, integral_const_mul, density_mean, add_sub_cancel_right]
  rfl

theorem R_exp_bound {M : ℝ} (hM : 0 < M) {N : ℕ}
    (hs : ∀ j : Fin N, microRadius M j < 1/4) (i j : Fin N) :
    ‖R M i j‖ ≤ C * Real.exp (-(π * Real.sqrt 5 / (6*M)) * Real.sqrt (N:ℝ)) := by
  simpa only [microEnvelope_eq, neg_mul] using R_bound hM hs i j

end FPW.CrossDisk
