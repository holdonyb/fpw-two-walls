import FPW.Prelude
import FPW.LogCircleAux
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Circle log convolution on the mean-zero Sobolev scale

All integrals on the circle use its probability Haar measure. The kernel has
a logarithmic singularity at the origin, and its value there is immaterial.
-/

noncomputable section

namespace FPW

open MeasureTheory AddCircle
open scoped Real ENNReal Convolution

local instance : Fact (0 < (2 : ℝ) * π) := ⟨by positivity⟩

abbrev LogTheta := AddCircle (2 * π)
abbrev logCircleMeasure : Measure LogTheta := haarAddCircle
abbrev LogCircleL2 := Lp ℂ 2 logCircleMeasure

/-- Chord kernel, with the real logarithm embedded into ℂ. -/
def logCircleKernel (x : LogTheta) : ℂ :=
  (Real.log ‖fourier 1 x - 1‖ : ℂ)

private theorem log_angular_mode (n : ℤ) (x : ℝ) :
    fourier n (x : LogTheta) = Complex.exp ((n : ℂ) * (x : ℂ) * Complex.I) := by
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [fourier_coe_apply]
  congr 1
  push_cast
  field_simp

theorem logCircleKernel_coeff (n : ℤ) :
    fourierCoeff logCircleKernel n = logCircleCoeff n := by
  rw [fourierCoeff_eq_intervalIntegral _ _ 0, zero_add, Complex.real_smul, logCircleCoeff]
  push_cast
  rw [one_div]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [smul_eq_mul, logCircleKernel, log_angular_mode, log_angular_mode, Int.cast_neg,
    Int.cast_one, one_mul]

/-- The first coefficient is nonzero. Its integrand is therefore integrable,
and multiplying it by the opposite unit character recovers the kernel. -/
theorem logCircleKernel_integrable : Integrable logCircleKernel logCircleMeasure := by
  have hi : Integrable (fun t : LogTheta => fourier (-1) t • logCircleKernel t)
      logCircleMeasure := by
    by_contra h
    have hz : fourierCoeff logCircleKernel 1 = 0 := integral_undef h
    rw [logCircleKernel_coeff, logCircleCoeff_eq] at hz
    norm_num at hz
  have hj := hi.fourier_smul 1
  simpa only [smul_smul, ← fourier_add, add_neg_cancel, fourier_zero, one_smul] using hj

/-- Convolution is the actual angular integral, defined before taking Fourier coefficients. -/
def logCircleConvolution (f : LogTheta → ℂ) (x : LogTheta) : ℂ :=
  ∫ y, logCircleKernel y * f (x - y) ∂logCircleMeasure

theorem logCircleConvolution_coeff {f : LogTheta → ℂ} (hf : Integrable f logCircleMeasure)
    (n : ℤ) :
    fourierCoeff (logCircleConvolution f) n = logCircleCoeff n * fourierCoeff f n := by
  rw [← logCircleKernel_coeff]
  have h := integral_convolution (ContinuousLinearMap.mul ℂ ℂ)
    (logCircleKernel_integrable.fourier_smul (-n)) (hf.fourier_smul (-n))
  refine Eq.trans ?_ h
  unfold fourierCoeff
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [smul_eq_mul, logCircleConvolution, ← integral_const_mul, convolution_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have he : fourier (-n) y * fourier (-n) (x - y) = fourier (-n) x := by
    rw [fourier_apply, fourier_apply, fourier_apply, ← Circle.coe_mul,
      ← toCircle_add, ← smul_add, add_comm y, sub_add_cancel]
  dsimp only
  rw [ContinuousLinearMap.mul_apply', smul_eq_mul, smul_eq_mul, ← he]
  ring

private theorem log_young_sq {a g : LogTheta → ℂ} (ha : Integrable a logCircleMeasure)
    (hag : Integrable (fun y => a y * g y) logCircleMeasure)
    (hq : Integrable (fun y => ‖a y‖ * ‖g y‖ ^ 2) logCircleMeasure) :
    ‖∫ y, a y * g y ∂logCircleMeasure‖ ^ 2 ≤
      (1 + ∫ y, ‖a y‖ ∂logCircleMeasure) ^ 2 *
      ∫ y, ‖a y‖ * ‖g y‖ ^ 2 ∂logCircleMeasure := by
  let r := ‖∫ y, a y * g y ∂logCircleMeasure‖
  let c := ∫ y, ‖a y‖ ∂logCircleMeasure
  let C := 1 + c
  have hc : 0 ≤ c := integral_nonneg fun y => norm_nonneg _
  have hr : 0 ≤ r := norm_nonneg _
  have hC : 0 ≤ C := by unfold C; positivity
  have hs : 2 * r * C * (∫ y, ‖a y * g y‖ ∂logCircleMeasure) ≤
      r ^ 2 * c + C ^ 2 * ∫ y, ‖a y‖ * ‖g y‖ ^ 2 ∂logCircleMeasure := by
    unfold c
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (ha.norm.const_mul (r ^ 2)) (hq.const_mul (C ^ 2))]
    refine integral_mono (hag.norm.const_mul _)
      ((ha.norm.const_mul _).add (hq.const_mul _)) fun y => ?_
    dsimp only
    rw [norm_mul]
    linarith only [mul_nonneg (norm_nonneg (a y)) (sq_nonneg (r - C * ‖g y‖))]
  have ht := (mul_le_mul_of_nonneg_left
    (norm_integral_le_integral_norm (μ := logCircleMeasure) (fun y => a y * g y))
    (show 0 ≤ 2 * r * C by positivity)).trans hs
  change r ^ 2 ≤ C ^ 2 * _
  change 2 * r * C * r ≤ r ^ 2 * c + C ^ 2 * _ at ht
  unfold C at ht ⊢
  linarith only [ht, mul_nonneg (sq_nonneg r) (add_nonneg zero_le_one hc)]

/-- L¹ against L² is in L². The estimate is used only for membership. -/
theorem logCircleConvolution_memLp {f : LogTheta → ℂ} (hf : MemLp f 2 logCircleMeasure) :
    MemLp (logCircleConvolution f) 2 logCircleMeasure := by
  have hf₁ := hf.integrable (by norm_num)
  have hf₂ := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have ha := logCircleKernel_integrable
  have hi : Integrable (logCircleConvolution f) logCircleMeasure :=
    ha.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hf₁
  have hg := ha.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hf₁
  have hq := ha.norm.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hf₂
  have hdom := hq.integral_prod_left.const_mul
    ((1 + ∫ y, ‖logCircleKernel y‖ ∂logCircleMeasure) ^ 2)
  rw [memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable]
  refine hdom.mono' (hi.aestronglyMeasurable.norm.pow 2) ?_
  filter_upwards [hg.prod_right_ae, hq.prod_right_ae] with x hxi hxq
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact log_young_sq (g := fun y => f (x - y)) ha hxi hxq

/-- Haar convolution as an L² equivalence class. -/
def logCircleOp (f : LogCircleL2) : LogCircleL2 :=
  (logCircleConvolution_memLp (Lp.memLp f)).toLp _

theorem logCircleOp_coeff (f : LogCircleL2) (n : ℤ) :
    fourierCoeff (logCircleOp f) n = logCircleCoeff n * fourierCoeff f n := by
  rw [logCircleOp, fourierCoeff_congr_ae (MemLp.coeFn_toLp _)]
  exact logCircleConvolution_coeff ((Lp.memLp f).integrable (by norm_num)) n

/-! ## Inversion in the Fourier definition of the periodic H¹ space -/

abbrev LogCircleSeq := lp (fun _ : ℤ => ℂ) 2

/-- Multiplier of the absolute derivative in the period 2π convention. -/
def logCircleWeighted (g : LogCircleL2) (n : ℤ) : ℂ :=
  (n.natAbs : ℂ) * fourierCoeff g n

/-- Zero means vanishing average. The Sobolev condition is on all modes. -/
def LogCircleH1Zero (g : LogCircleL2) : Prop :=
  fourierCoeff g 0 = 0 ∧ Memℓp (logCircleWeighted g) 2

def logCircleGradient (g : LogCircleL2) (hg : LogCircleH1Zero g) : LogCircleSeq :=
  ⟨logCircleWeighted g, hg.2⟩

/-- A scalar is included to cover both log |z-1| and the Hankel principal kernel. -/
def logCircleScaled (c : ℂ) (f : LogCircleL2) : LogCircleL2 := c • logCircleOp f

theorem logCircleScaled_coeff (c : ℂ) (f : LogCircleL2) (n : ℤ) :
    fourierCoeff (logCircleScaled c f) n = c * (logCircleCoeff n * fourierCoeff f n) := by
  rw [← fourierBasis_repr, logCircleScaled, map_smul, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, fourierBasis_repr, logCircleOp_coeff]

theorem logCircleWeighted_scaled (c : ℂ) {f : LogCircleL2} (hf : fourierCoeff f 0 = 0) :
    logCircleWeighted (logCircleScaled c f) =
      ⇑((-(c / 2)) • fourierBasis.repr f) := by
  funext n
  rw [logCircleWeighted, logCircleScaled_coeff, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    fourierBasis_repr]
  by_cases hn : n = 0
  · simp [hn, hf]
  · have ha : (n.natAbs : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [logCircleCoeff_ne_zero hn]
    field_simp

theorem logCircleScaled_H1 (c : ℂ) {f : LogCircleL2} (hf : fourierCoeff f 0 = 0) :
    LogCircleH1Zero (logCircleScaled c f) := by
  refine ⟨by rw [logCircleScaled_coeff, hf, mul_zero, mul_zero], ?_⟩
  rw [logCircleWeighted_scaled c hf]
  exact lp.memℓp _

theorem logCircleGradient_scaled (c : ℂ) {f : LogCircleL2} (hf : fourierCoeff f 0 = 0) :
    logCircleGradient (logCircleScaled c f) (logCircleScaled_H1 c hf) =
      (-(c / 2)) • fourierBasis.repr f :=
  lp.ext (logCircleWeighted_scaled c hf)

/-- Explicit inverse obtained by Fourier synthesis of (-2/c) |n| times the data. -/
def logCircleInverse (c : ℂ) (g : LogCircleL2) (hg : LogCircleH1Zero g) : LogCircleL2 :=
  fourierBasis.repr.symm ((-(c / 2))⁻¹ • logCircleGradient g hg)

theorem logCircleInverse_coeff (c : ℂ) (g : LogCircleL2) (hg : LogCircleH1Zero g) (n : ℤ) :
    fourierCoeff (logCircleInverse c g hg) n = (-(c / 2))⁻¹ * logCircleWeighted g n := by
  rw [← fourierBasis_repr, logCircleInverse, LinearIsometryEquiv.apply_symm_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  rfl

theorem logCircleInverse_zero (c : ℂ) (g : LogCircleL2) (hg : LogCircleH1Zero g) :
    fourierCoeff (logCircleInverse c g hg) 0 = 0 := by
  rw [logCircleInverse_coeff, logCircleWeighted, hg.1, mul_zero, mul_zero]

theorem logCircleInverse_left (c : ℂ) (hc : c ≠ 0) {f : LogCircleL2}
    (hf : fourierCoeff f 0 = 0) :
    logCircleInverse c (logCircleScaled c f) (logCircleScaled_H1 c hf) = f := by
  have hn : -(c / 2) ≠ (0 : ℂ) := neg_ne_zero.mpr (div_ne_zero hc two_ne_zero)
  rw [logCircleInverse, logCircleGradient_scaled c hf, inv_smul_smul₀ hn,
    LinearIsometryEquiv.symm_apply_apply]

theorem logCircleInverse_right (c : ℂ) (hc : c ≠ 0) (g : LogCircleL2)
    (hg : LogCircleH1Zero g) :
    logCircleScaled c (logCircleInverse c g hg) = g := by
  apply (@fourierBasis (2 * π) _).repr.injective
  apply lp.ext
  funext n
  rw [fourierBasis_repr, fourierBasis_repr, logCircleScaled_coeff, logCircleInverse_coeff,
    logCircleWeighted]
  by_cases hn : n = 0
  · simp [hn, hg.1]
  · have ha : (n.natAbs : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [logCircleCoeff_ne_zero hn]
    field_simp

theorem logCircleGradient_norm (c : ℂ) {f : LogCircleL2} (hf : fourierCoeff f 0 = 0) :
    ‖logCircleGradient (logCircleScaled c f) (logCircleScaled_H1 c hf)‖ =
      ‖c‖ / 2 * ‖f‖ := by
  rw [logCircleGradient_scaled c hf, norm_smul, LinearIsometryEquiv.norm_map, norm_neg, norm_div]
  norm_num

theorem logCircleInverse_norm (c : ℂ) (g : LogCircleL2) (hg : LogCircleH1Zero g) :
    ‖logCircleInverse c g hg‖ = (2 / ‖c‖) * ‖logCircleGradient g hg‖ := by
  rw [logCircleInverse, LinearIsometryEquiv.norm_map, norm_smul, norm_inv, norm_neg,
    norm_div, inv_div]
  norm_num

/-! ## The continuous linear equivalence

The H¹ space is the graph of the Fourier multiplier |n| in L² × ℓ². Its
product norm is the max of the two norms. On mean-zero data this equals
the homogeneous derivative norm by the circle Poincaré inequality.
-/

private theorem log_coeff_zero (n : ℤ) :
    fourierCoeff (0 : LogCircleL2) n = 0 := by
  rw [← fourierBasis_repr, map_zero, lp.coeFn_zero]
  rfl

private theorem log_coeff_add (f g : LogCircleL2) (n : ℤ) :
    fourierCoeff (f + g : LogCircleL2) n = fourierCoeff f n + fourierCoeff g n := by
  rw [← fourierBasis_repr, map_add, lp.coeFn_add, Pi.add_apply,
    fourierBasis_repr, fourierBasis_repr]

private theorem log_coeff_smul (c : ℂ) (f : LogCircleL2) (n : ℤ) :
    fourierCoeff (c • f : LogCircleL2) n = c * fourierCoeff f n := by
  rw [← fourierBasis_repr, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    fourierBasis_repr]

def logCircleSources : Submodule ℂ LogCircleL2 where
  carrier := {f | fourierCoeff f 0 = 0}
  zero_mem' := log_coeff_zero 0
  add_mem' := by
    intro f g hf hg
    change fourierCoeff f 0 = 0 at hf
    change fourierCoeff g 0 = 0 at hg
    change fourierCoeff (f + g : LogCircleL2) 0 = 0
    rw [log_coeff_add, hf, hg, add_zero]
  smul_mem' := by
    intro c f hf
    change fourierCoeff f 0 = 0 at hf
    change fourierCoeff (c • f : LogCircleL2) 0 = 0
    rw [log_coeff_smul, hf, mul_zero]

def logCircleTraces : Submodule ℂ (LogCircleL2 × LogCircleSeq) where
  carrier := {p | fourierCoeff p.1 0 = 0 ∧ ∀ n, p.2 n = logCircleWeighted p.1 n}
  zero_mem' := by
    refine ⟨log_coeff_zero 0, fun n => ?_⟩
    change (0 : LogCircleSeq) n = logCircleWeighted 0 n
    rw [lp.coeFn_zero, logCircleWeighted, log_coeff_zero, mul_zero]
    rfl
  add_mem' := by
    intro p q hp hq
    rcases hp with ⟨hp₀, hp⟩
    rcases hq with ⟨hq₀, hq⟩
    constructor
    · change fourierCoeff (p.1 + q.1 : LogCircleL2) 0 = 0
      rw [log_coeff_add, hp₀, hq₀, add_zero]
    · intro n
      change (p.2 + q.2) n = logCircleWeighted (p.1 + q.1) n
      rw [lp.coeFn_add, Pi.add_apply, hp, hq]
      simp only [logCircleWeighted, log_coeff_add, mul_add]
  smul_mem' := by
    intro c p hp
    rcases hp with ⟨hp₀, hp⟩
    constructor
    · change fourierCoeff (c • p.1 : LogCircleL2) 0 = 0
      rw [log_coeff_smul, hp₀, mul_zero]
    · intro n
      change (c • p.2) n = logCircleWeighted (c • p.1) n
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hp]
      simp only [logCircleWeighted, log_coeff_smul]
      ring

theorem logCircleSource_zero (f : logCircleSources) : fourierCoeff f.val 0 = 0 :=
  f.property

theorem logCircleTrace_data (g : logCircleTraces) :
    fourierCoeff g.val.1 0 = 0 ∧ ∀ n, g.val.2 n = logCircleWeighted g.val.1 n :=
  g.property

theorem logCircleTrace_H1 (g : logCircleTraces) : LogCircleH1Zero g.val.1 := by
  refine ⟨(logCircleTrace_data g).1, ?_⟩
  rw [← funext (logCircleTrace_data g).2]
  exact lp.memℓp _

theorem logCircleTrace_gradient (g : logCircleTraces) :
    logCircleGradient g.val.1 (logCircleTrace_H1 g) = g.val.2 :=
  lp.ext (funext (logCircleTrace_data g).2).symm

theorem logCircleTrace_ext {g h : logCircleTraces} (he : g.val.1 = h.val.1) : g = h := by
  refine Subtype.ext (Prod.ext he (lp.ext ?_))
  rw [funext (logCircleTrace_data g).2, funext (logCircleTrace_data h).2, he]

/-- Poincaré on the mean-zero graph gives the exact derivative norm. -/
theorem logCircleTrace_norm (g : logCircleTraces) : ‖g‖ = ‖g.val.2‖ := by
  change max ‖g.val.1‖ ‖g.val.2‖ = ‖g.val.2‖
  apply max_eq_right
  rw [← (@fourierBasis (2 * π) _).repr.norm_map g.val.1]
  apply lp.norm_mono (by norm_num)
  intro n
  rw [fourierBasis_repr, (logCircleTrace_data g).2, logCircleWeighted, norm_mul,
    Complex.norm_natCast]
  by_cases hn : n = 0
  · simp [hn, (logCircleTrace_data g).1]
  · have ha : 1 ≤ (n.natAbs : ℝ) := by exact_mod_cast (show 1 ≤ n.natAbs by omega)
    exact le_mul_of_one_le_left (norm_nonneg _) ha

def logCircleToTraces (c : ℂ) (f : logCircleSources) : logCircleTraces :=
  let h := logCircleScaled_H1 c (logCircleSource_zero f)
  ⟨(logCircleScaled c f.val, logCircleGradient _ h), h.1, fun _ => rfl⟩

def logCircleFromTraces (c : ℂ) (g : logCircleTraces) : logCircleSources :=
  ⟨logCircleInverse c g.val.1 (logCircleTrace_H1 g),
    logCircleInverse_zero c g.val.1 (logCircleTrace_H1 g)⟩

theorem logCircleToTraces_norm (c : ℂ) (f : logCircleSources) :
    ‖logCircleToTraces c f‖ = ‖c‖ / 2 * ‖f‖ := by
  rw [logCircleTrace_norm]
  exact logCircleGradient_norm c (logCircleSource_zero f)

theorem logCircleFromTraces_norm (c : ℂ) (g : logCircleTraces) :
    ‖logCircleFromTraces c g‖ = (2 / ‖c‖) * ‖g‖ := by
  rw [logCircleTrace_norm]
  change ‖logCircleInverse c g.val.1 (logCircleTrace_H1 g)‖ = _
  rw [logCircleInverse_norm, logCircleTrace_gradient]

def logCircleLinearEquiv (c : ℂ) (hc : c ≠ 0) : logCircleSources ≃ₗ[ℂ] logCircleTraces where
  toFun := logCircleToTraces c
  invFun := logCircleFromTraces c
  left_inv f := Subtype.ext (logCircleInverse_left c hc (logCircleSource_zero f))
  right_inv g := logCircleTrace_ext (logCircleInverse_right c hc g.val.1 (logCircleTrace_H1 g))
  map_add' f g := by
    apply logCircleTrace_ext
    change logCircleScaled c (f.val + g.val) = logCircleScaled c f.val + logCircleScaled c g.val
    apply (@fourierBasis (2 * π) _).repr.injective
    apply lp.ext
    funext n
    rw [fourierBasis_repr, fourierBasis_repr, log_coeff_add, logCircleScaled_coeff,
      logCircleScaled_coeff, logCircleScaled_coeff, log_coeff_add]
    ring
  map_smul' d f := by
    apply logCircleTrace_ext
    change logCircleScaled c (d • f.val) = d • logCircleScaled c f.val
    apply (@fourierBasis (2 * π) _).repr.injective
    apply lp.ext
    funext n
    rw [fourierBasis_repr, fourierBasis_repr, log_coeff_smul, logCircleScaled_coeff,
      logCircleScaled_coeff, log_coeff_smul]
    ring

/-- Bounded isomorphism from mean-zero L² to mean-zero periodic H¹. -/
def logCircleEquiv (c : ℂ) (hc : c ≠ 0) : logCircleSources ≃L[ℂ] logCircleTraces :=
  (logCircleLinearEquiv c hc).toContinuousLinearEquivOfBounds (‖c‖ / 2) (2 / ‖c‖)
    (fun f => (logCircleToTraces_norm c f).le) (fun g => (logCircleFromTraces_norm c g).le)

theorem logCircleEquiv_ae (c : ℂ) (hc : c ≠ 0) (f : logCircleSources) :
    ((logCircleEquiv c hc f).val.1 : LogTheta → ℂ) =ᵐ[logCircleMeasure]
      (fun x => c * ∫ y, logCircleKernel y * f.val (x - y) ∂logCircleMeasure) := by
  change ⇑(c • logCircleOp f.val : LogCircleL2) =ᵐ[logCircleMeasure] _
  refine (Lp.coeFn_smul c (logCircleOp f.val)).trans ?_
  filter_upwards [(logCircleConvolution_memLp (Lp.memLp f.val)).coeFn_toLp] with x hx
  change c * _ = c * _
  exact congrArg (c * ·) hx

/-- Rotating both points by the inverse of the source phase leaves chord length unchanged. -/
theorem logCircleKernel_sub (x y : LogTheta) :
    logCircleKernel (x - y) = (Real.log ‖fourier 1 x - fourier 1 y‖ : ℂ) := by
  have hp : fourier 1 (x - y) * fourier 1 y = fourier 1 x := by
    rw [fourier_apply, fourier_apply, fourier_apply, ← Circle.coe_mul,
      ← toCircle_add, ← smul_add, sub_add_cancel]
  have hnorm : ‖fourier 1 x - fourier 1 y‖ = ‖fourier 1 (x - y) - 1‖ := by
    calc
      _ = ‖(fourier 1 (x - y) - 1) * fourier 1 y‖ := by rw [sub_mul, one_mul, hp]
      _ = _ := by rw [norm_mul, show ‖fourier 1 y‖ = 1 from Circle.norm_coe _, mul_one]
  rw [hnorm]
  rfl

/-- The equivalence acts by the geometric two-point single-layer integral. -/
theorem logCircleEquiv_chord_ae (c : ℂ) (hc : c ≠ 0) (f : logCircleSources) :
    ((logCircleEquiv c hc f).val.1 : LogTheta → ℂ) =ᵐ[logCircleMeasure]
      (fun x => c * ∫ y, (Real.log ‖fourier 1 x - fourier 1 y‖ : ℂ) *
        f.val y ∂logCircleMeasure) := by
  refine (logCircleEquiv_ae c hc f).trans (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← integral_sub_left_eq_self _ logCircleMeasure x]
  simp only [sub_sub_cancel, logCircleKernel_sub]

/-- The graph condition is precisely the usual inhomogeneous Fourier summability. -/
theorem logCircleH1Zero_iff (g : LogCircleL2) :
    LogCircleH1Zero g ↔ fourierCoeff g 0 = 0 ∧ Summable
      (fun n : ℤ => (1 + (n.natAbs : ℝ) ^ 2) * ‖fourierCoeff g n‖ ^ 2) := by
  have h : Memℓp (logCircleWeighted g) 2 ↔
      Summable (fun n : ℤ => (n.natAbs : ℝ) ^ 2 * ‖fourierCoeff g n‖ ^ 2) := by
    rw [memℓp_gen_iff (by norm_num)]
    simp [logCircleWeighted, mul_pow]
  unfold LogCircleH1Zero
  rw [h]
  refine and_congr_right fun _ => ⟨fun hg => ?_, fun hg => ?_⟩
  · simpa only [add_mul, one_mul] using (hasSum_sq_fourierCoeff g).summable.add hg
  · refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hg
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg _)

theorem logCircleTrace_iff (g : LogCircleL2) :
    LogCircleH1Zero g ↔ ∃ t : logCircleTraces, t.val.1 = g := by
  constructor
  · exact fun h => ⟨⟨(g, logCircleGradient g h), h.1, fun _ => rfl⟩, rfl⟩
  · rintro ⟨t, rfl⟩
    exact logCircleTrace_H1 t

private theorem log_coeff_continuous (n : ℤ) :
    Continuous (fun f : LogCircleL2 => fourierCoeff f n) := by
  simp_rw [← fourierBasis_repr]
  exact (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 n).continuous.comp
    (@fourierBasis (2 * π) _).repr.continuous

theorem logCircleSources_closed : IsClosed (logCircleSources : Set LogCircleL2) :=
  isClosed_eq (log_coeff_continuous 0) continuous_const

theorem logCircleTraces_closed :
    IsClosed (logCircleTraces : Set (LogCircleL2 × LogCircleSeq)) := by
  have h₀ : IsClosed {p : LogCircleL2 × LogCircleSeq | fourierCoeff p.1 0 = 0} :=
    isClosed_eq ((log_coeff_continuous 0).comp continuous_fst) continuous_const
  have hd : IsClosed {p : LogCircleL2 × LogCircleSeq |
      ∀ n, p.2 n = logCircleWeighted p.1 n} := by
    rw [Set.setOf_forall]
    refine isClosed_iInter fun n => ?_
    exact isClosed_eq ((lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 n).continuous.comp continuous_snd)
      (continuous_const.mul ((log_coeff_continuous n).comp continuous_fst))
  exact h₀.inter hd

instance logCircleSources_complete : CompleteSpace logCircleSources :=
  logCircleSources_closed.completeSpace_coe

instance logCircleTraces_complete : CompleteSpace logCircleTraces :=
  logCircleTraces_closed.completeSpace_coe

/-! ## Principal part of the angular single layer with the unscaled Hankel kernel -/

def hankelLogFactor : ℂ := 2 * Complex.I / (π : ℂ)

theorem hankelLogFactor_ne : hankelLogFactor ≠ 0 :=
  div_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)

theorem hankelLogFactor_norm : ‖hankelLogFactor‖ = 2 / π := by
  rw [hankelLogFactor, norm_div, norm_mul, Complex.norm_I, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  norm_num

def hankelLogEquiv : logCircleSources ≃L[ℂ] logCircleTraces :=
  logCircleEquiv hankelLogFactor hankelLogFactor_ne

theorem hankelLogEquiv_coeff (f : logCircleSources) {n : ℤ} (hn : n ≠ 0) :
    fourierCoeff (hankelLogEquiv f).val.1 n =
      -Complex.I / ((π : ℂ) * (n.natAbs : ℂ)) * fourierCoeff f.val n := by
  change fourierCoeff (logCircleScaled hankelLogFactor f.val) n = _
  rw [logCircleScaled_coeff, logCircleCoeff_ne_zero hn, hankelLogFactor]
  have ha : (n.natAbs : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

theorem hankelLogEquiv_symm_coeff (g : logCircleTraces) (n : ℤ) :
    fourierCoeff (hankelLogEquiv.symm g).val n =
      Complex.I * (π : ℂ) * (n.natAbs : ℂ) * fourierCoeff g.val.1 n := by
  change fourierCoeff (logCircleInverse hankelLogFactor g.val.1 (logCircleTrace_H1 g)) n = _
  rw [logCircleInverse_coeff, logCircleWeighted, hankelLogFactor]
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hi := Complex.I_ne_zero
  field_simp
  rw [Complex.I_sq]
  ring

theorem hankelLogEquiv_norm (f : logCircleSources) :
    ‖hankelLogEquiv f‖ = (1 / π) * ‖f‖ := by
  change ‖logCircleToTraces hankelLogFactor f‖ = _
  rw [logCircleToTraces_norm, hankelLogFactor_norm]
  ring

theorem hankelLogEquiv_symm_norm (g : logCircleTraces) :
    ‖hankelLogEquiv.symm g‖ = π * ‖g‖ := by
  change ‖logCircleFromTraces hankelLogFactor g‖ = _
  rw [logCircleFromTraces_norm, hankelLogFactor_norm]
  field_simp

theorem hankelLogEquiv_symm_opNorm_le :
    ‖hankelLogEquiv.symm.toContinuousLinearMap‖ ≤ π :=
  ContinuousLinearMap.opNorm_le_bound _ Real.pi_pos.le
    (fun g => (hankelLogEquiv_symm_norm g).le)

end FPW
