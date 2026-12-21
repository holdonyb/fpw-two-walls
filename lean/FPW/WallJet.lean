import FPW.WallDiagonal
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# A bounded linear trace map on unconstrained pairs of L² functions

For genuine periodic jets it recovers the value in the split H¹ space.
It is defined on the whole product so analytic dependence of the two
components suffices. Compatibility is used only to identify the trace.
-/
noncomputable section
namespace FPW.WallSolve
open AddCircle CircleSelf MeasureTheory Set Filter
open scoped Real Topology ENNReal

local instance : Fact (0 < (2 : ℝ) * π) := ⟨by positivity⟩

def angle (u : LogTheta) : ℝ := (equivIoc (2 * π) 0 u).val

theorem angle_measurable : Measurable angle :=
  measurable_subtype_coe.comp (measurableEquivIoc (2 * π) 0).measurable

@[simp] theorem coe_angle (u : LogTheta) : (angle u : LogTheta) = u := coe_equivIoc

private def signFactor (n : ℤ) : ℂ := (n.natAbs : ℂ) / (Complex.I * (n : ℂ))

private theorem signFactor_bound (n : ℤ) : ‖signFactor n‖ ≤ 1 := by
  rw [signFactor, norm_div, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_intCast, Complex.norm_natCast, ← Int.cast_abs, ← Int.natCast_natAbs,
    Int.cast_natCast]
  by_cases h : (n.natAbs : ℝ) = 0
  · rw [h, div_zero]
    exact zero_le_one
  · rw [div_self h]

private theorem sign_mul_le (y : LogCircleSeq) (n : ℤ) : ‖signFactor n * y n‖ ≤ ‖y n‖ := by
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (signFactor_bound n)

private def signLinear : LogCircleSeq →ₗ[ℂ] LogCircleSeq where
  toFun y := ⟨fun n => signFactor n * y n, (lp.memℓp y).mono' (sign_mul_le y)⟩
  map_add' y z := by
    apply lp.ext
    funext n
    change signFactor n * (y n + z n) = signFactor n * y n + signFactor n * z n
    exact mul_add _ _ _
  map_smul' c y := by
    apply lp.ext
    funext n
    change signFactor n * (c * y n) = c * (signFactor n * y n)
    exact mul_left_comm _ _ _

private def signOp : LogCircleSeq →L[ℂ] LogCircleSeq :=
  signLinear.mkContinuous 1 (by
    intro y
    rw [one_mul]
    exact lp.norm_mono (by norm_num) (sign_mul_le y))

private def meanOp : LogCircleSeq →L[ℂ] LogCircleSeq :=
  (lp.singleContinuousLinearMap ℂ (fun _ : ℤ => ℂ) 2 0).comp
    (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 0)

private def toSeq : (LogCircleL2 × LogCircleL2) →L[ℂ] LogCircleSeq :=
  let e := (@fourierBasis (2 * π) _).repr.toContinuousLinearEquiv.toContinuousLinearMap
  (meanOp.comp (e.comp (ContinuousLinearMap.fst ℂ _ _))) +
    (signOp.comp (e.comp (ContinuousLinearMap.snd ℂ _ _)))

/-- A continuous linear extension of the map (f, f') ↦ trace f. -/
def jetTrace : (LogCircleL2 × LogCircleL2) →L[ℂ] Trace :=
  WallDiagonal.coordinates.symm.toContinuousLinearMap.comp toSeq

private theorem toSeq_apply (p q : LogCircleL2) (n : ℤ) :
    toSeq (p,q) n = (Pi.single 0 (fourierCoeff p 0) : ℤ → ℂ) n + signFactor n * fourierCoeff q n := by
  change (lp.single 2 0 (fourierBasis.repr p 0) + signOp (fourierBasis.repr q)
    : LogCircleSeq) n = _
  rw [lp.coeFn_add, Pi.add_apply, lp.single_apply, fourierBasis_repr]
  change (Pi.single 0 (fourierCoeff p 0) : ℤ → ℂ) n + signFactor n * fourierBasis.repr q n = _
  rw [fourierBasis_repr]

private theorem weighted_lift {f g : ℝ → ℂ} (hfg : ∀ t, HasDerivAt f (g t) t)
    (hg : Continuous g) (hp : f (2 * π) = f 0) {n : ℤ} (hn : n ≠ 0) :
    WallDiagonal.weight n.natAbs * fourierCoeff (liftIoc (2 * π) 0 f) n =
      signFactor n * fourierCoeff (liftIoc (2 * π) 0 g) n := by
  have hh := fourierCoeffOn_of_hasDerivAt (show 0 < (0 : ℝ) + 2 * π by positivity) hn
    (fun t _ => hfg t) (hg.intervalIntegrable _ _)
  rw [show f (0 + 2 * π) = f 0 by rwa [zero_add], sub_self, mul_zero] at hh
  rw [fourierCoeff_liftIoc_eq, fourierCoeff_liftIoc_eq, hh, WallDiagonal.weight,
    if_neg (by omega : n.natAbs ≠ 0), signFactor]
  have hi : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp
  ring

theorem jetTrace_ae {p q : LogCircleL2} {f g : ℝ → ℂ}
    (hp : (p : LogTheta → ℂ) =ᵐ[logCircleMeasure] fun u => f (angle u))
    (hq : (q : LogTheta → ℂ) =ᵐ[logCircleMeasure] fun u => g (angle u))
    (hfg : ∀ t, HasDerivAt f (g t) t) (hg : Continuous g) (hper : f (2 * π) = f 0) :
    trace (jetTrace (p,q)) =ᵐ[logCircleMeasure] fun u => f (angle u) := by
  let r := jetTrace (p,q)
  have hr : MemLp (trace r) 2 logCircleMeasure :=
    (memLp_const r.1).add (Lp.memLp r.2.val.1)
  have he : hr.toLp _ = p := by
    apply (@fourierBasis (2 * π) _).repr.injective
    apply lp.ext
    funext n
    rw [fourierBasis_repr, fourierBasis_repr, fourierCoeff_congr_ae hr.coeFn_toLp]
    apply mul_left_cancel₀ (WallDiagonal.weight_ne n.natAbs)
    rw [← WallDiagonal.coordinates_apply, show WallDiagonal.coordinates r =
      toSeq (p,q) from ContinuousLinearEquiv.apply_symm_apply _ _, toSeq_apply]
    by_cases hn : n = 0
    · simp [hn, signFactor, WallDiagonal.weight]
    rw [Pi.single_eq_of_ne hn, zero_add, fourierCoeff_congr_ae hp, fourierCoeff_congr_ae hq]
    exact (weighted_lift hfg hg hper hn).symm
  refine hr.coeFn_toLp.symm.trans ?_
  rw [he]
  exact hp

theorem l2_of_uniform {f : LogTheta → ℂ} (hf : MemLp f 2 logCircleMeasure) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ t, ‖f t‖ ≤ C) : ‖hf.toLp _‖ ≤ C := by
  have hh := eLpNorm_le_of_ae_bound (μ := logCircleMeasure) (p := 2) (Eventually.of_forall h)
  rw [measure_univ, ENNReal.one_rpow, one_mul] at hh
  rw [Lp.norm_toLp]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq (ENNReal.toReal_ofReal hC)

abbrev AngleFun := BoundedContinuousFunction ℝ ℂ

private theorem angleMem (f : AngleFun) :
    MemLp (fun t => f (angle t)) 2 logCircleMeasure :=
  MemLp.of_bound (f.continuous.measurable.comp angle_measurable).aestronglyMeasurable ‖f‖
    (Eventually.of_forall fun _ => f.norm_coe_le_norm _)

private def angularLinear : AngleFun →ₗ[ℂ] LogCircleL2 where
  toFun f := (angleMem f).toLp _
  map_add' f g := MemLp.toLp_add (angleMem f) (angleMem g)
  map_smul' c f := MemLp.toLp_const_smul c (angleMem f)

/-- Sampling on a fixed fundamental interval is bounded without imposing
periodicity on the ambient space of bounded continuous real-angle functions. -/
def angular : AngleFun →L[ℂ] LogCircleL2 :=
  angularLinear.mkContinuous 1 (by
    intro f
    rw [one_mul]
    exact l2_of_uniform (angleMem f) (norm_nonneg f) fun _ => f.norm_coe_le_norm _)

theorem angular_ae (f : AngleFun) :
    (angular f : LogTheta → ℂ) =ᵐ[logCircleMeasure] fun u => f (angle u) :=
  (angleMem f).coeFn_toLp

/-- Continuous linear evaluation on pairs of bounded angular functions. -/
def angularTrace : (AngleFun × AngleFun) →L[ℂ] Trace :=
  jetTrace.comp (angular.prodMap angular)

theorem angularTrace_ae {f g : AngleFun} (hfg : ∀ t, HasDerivAt f (g t) t)
    (hper : f (2 * π) = f 0) :
    trace (angularTrace (f,g)) =ᵐ[logCircleMeasure] fun u => f (angle u) :=
  jetTrace_ae (angular_ae f) (angular_ae g) hfg g.continuous hper

end FPW.WallSolve
