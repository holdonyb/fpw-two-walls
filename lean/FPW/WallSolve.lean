import FPW.WallJet
import FPW.CenterArray
import FPW.DeformedRadiator
import FPW.WallLayerShape
import FPW.CrossDisk
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The full central Dirichlet layer near the circle

We keep the constant logarithmic singularity in the circular isomorphism.
Only differences of regular kernels enter the perturbation of the operator.
The first two signed resonant modes stay on a fixed interior circle.
-/
noncomputable section
namespace FPW.WallSolve

open CircleSelf MeasureTheory AddCircle Set Filter WallDivide WallLayerShape
open scoped Real Topology ENNReal NNReal

set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 65000

local instance : Fact (0 < (2 : ℝ) * π) := ⟨by positivity⟩

/-! ## A bounded linear operator from angular kernels to layer operators -/

def integralKernel (k : B) (f : LogCircleL2) (t : ℝ) : ℂ :=
  ∫ v, k (t, angle v) * f v ∂logCircleMeasure

theorem integralKernel_int (k : B) (f : LogCircleL2) (t : ℝ) :
    Integrable (fun v => k (t, angle v) * f v) logCircleMeasure := by
  have hi := (Lp.memLp f).integrable (by norm_num)
  have hm : Measurable (fun v => k (t, angle v)) :=
    k.continuous.measurable.comp (measurable_const.prodMk angle_measurable)
  refine Integrable.mono' (hi.norm.const_mul ‖k‖)
    (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
  filter_upwards with v
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (k.norm_coe_le_norm _) (norm_nonneg _)

theorem integralKernel_cont (k : B) (f : LogCircleL2) : Continuous (integralKernel k f) := by
  refine continuous_of_dominated (F := fun t v => k (t, angle v) * f v)
    (fun t => (integralKernel_int k f t).aestronglyMeasurable) ?_
    (((Lp.memLp f).integrable (by norm_num)).norm.const_mul ‖k‖) ?_
  · intro t
    filter_upwards with v
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (k.norm_coe_le_norm _) (norm_nonneg _)
  · filter_upwards with v
    exact (k.continuous.comp (continuous_id.prodMk continuous_const)).mul continuous_const

theorem density_l1 (f : LogCircleL2) : (∫ v, ‖f v‖ ∂logCircleMeasure) ≤ ‖f‖ := by
  have hm := Lp.memLp f
  rw [integral_norm_eq_lintegral_enorm hm.aestronglyMeasurable,
    ← eLpNorm_one_eq_lintegral_enorm]
  exact (ENNReal.toReal_mono hm.2.ne
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) hm.aestronglyMeasurable)).trans_eq
      (Lp.norm_def _).symm

theorem integralKernel_bound (k : B) (f : LogCircleL2) (t : ℝ) :
    ‖integralKernel k f t‖ ≤ ‖k‖ * ‖f‖ := by
  have hi := (Lp.memLp f).integrable (by norm_num)
  refine (norm_integral_le_of_norm_le (hi.norm.const_mul ‖k‖) ?_).trans ?_
  · filter_upwards with v
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (k.norm_coe_le_norm _) (norm_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (density_l1 f) (norm_nonneg _)

theorem integralKernel_deriv {k d : B} (hd : ∀ t v : ℝ,
    HasDerivAt (fun y => k (y,v)) (d (t,v)) t) (f : LogCircleL2) (t : ℝ) :
    HasDerivAt (integralKernel k f) (integralKernel d f t) t := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t v => k (t, angle v) * f v)
    (F' := fun t v => d (t, angle v) * f v)
    (s := Set.univ) (x₀ := t) univ_mem
    (Eventually.of_forall fun x => (integralKernel_int k f x).aestronglyMeasurable)
    (integralKernel_int k f t) (integralKernel_int d f t).aestronglyMeasurable ?_
    (((Lp.memLp f).integrable (by norm_num)).norm.const_mul ‖d‖) ?_).2
  · filter_upwards with v x _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (d.norm_coe_le_norm _) (norm_nonneg _)
  · filter_upwards with v x _
    exact (hd x (angle v)).mul_const _

private def applyKernel (k : B) (f : LogCircleL2) : AngleFun :=
  BoundedContinuousFunction.mkOfBound ⟨_, integralKernel_cont k f⟩
    (‖k‖ * ‖f‖ + ‖k‖ * ‖f‖) (fun x y => (dist_le_norm_add_norm _ _).trans
      (add_le_add (integralKernel_bound k f x) (integralKernel_bound k f y)))

private def kernelLinear (k : B) : LogCircleL2 →ₗ[ℂ] AngleFun where
  toFun := applyKernel k
  map_add' f g := by
    apply BoundedContinuousFunction.ext
    intro t
    change integralKernel k (f+g) t = integralKernel k f t + integralKernel k g t
    unfold integralKernel
    rw [← integral_add (integralKernel_int _ _ _) (integralKernel_int _ _ _)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add f g] with v hv
    rw [hv, Pi.add_apply, mul_add]
  map_smul' c f := by
    apply BoundedContinuousFunction.ext
    intro t
    change integralKernel k (c • f) t = c * integralKernel k f t
    unfold integralKernel
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c f] with v hv
    rw [hv, Pi.smul_apply, smul_eq_mul, mul_left_comm]

private def kernelOp (k : B) : LogCircleL2 →L[ℂ] AngleFun :=
  (kernelLinear k).mkContinuous ‖k‖ fun f =>
    (BoundedContinuousFunction.norm_le (by positivity)).mpr (integralKernel_bound k f)

private def assembleLinear : B →ₗ[ℂ] LogCircleL2 →L[ℂ] AngleFun where
  toFun := kernelOp
  map_add' k d := by
    apply ContinuousLinearMap.ext
    intro f
    apply BoundedContinuousFunction.ext
    intro t
    change integralKernel (k+d) f t = integralKernel k f t + integralKernel d f t
    unfold integralKernel
    simp_rw [BoundedContinuousFunction.add_apply, add_mul]
    exact integral_add (integralKernel_int _ _ _) (integralKernel_int _ _ _)
  map_smul' c k := by
    apply ContinuousLinearMap.ext
    intro f
    apply BoundedContinuousFunction.ext
    intro t
    change integralKernel (c • k) f t = c * integralKernel k f t
    unfold integralKernel
    simp_rw [BoundedContinuousFunction.smul_apply, smul_eq_mul, mul_assoc]
    exact integral_const_mul _ _

def assemble : B →L[ℂ] LogCircleL2 →L[ℂ] AngleFun :=
  assembleLinear.mkContinuous 1 (by
    intro k
    rw [one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f => ?_
    exact (BoundedContinuousFunction.norm_le (by positivity)).mpr (integralKernel_bound k f))

abbrev LayerOp := LogCircleL2 →L[ℂ] Trace

private def jetLinear : (B × B) →ₗ[ℂ] LayerOp where
  toFun p := angularTrace.comp ((assemble p.1).prod (assemble p.2))
  map_add' p q := by
    apply ContinuousLinearMap.ext
    intro f
    change angularTrace (assemble (p.1 + q.1) f, assemble (p.2 + q.2) f) =
      angularTrace (assemble p.1 f, assemble p.2 f) + angularTrace (assemble q.1 f, assemble q.2 f)
    rw [← map_add, map_add assemble, map_add assemble]
    rfl
  map_smul' c p := by
    apply ContinuousLinearMap.ext
    intro f
    change angularTrace (assemble (c • p.1) f, assemble (c • p.2) f) =
      c • angularTrace (assemble p.1 f, assemble p.2 f)
    rw [← map_smul, map_smul assemble, map_smul assemble]
    rfl

def jetOp : (B × B) →L[ℂ] LayerOp :=
  jetLinear.mkContinuous (‖angularTrace‖ * ‖assemble‖) (by
    intro p
    refine ContinuousLinearMap.opNorm_le_bound (jetLinear p)
      (mul_nonneg (mul_nonneg (norm_nonneg angularTrace) (norm_nonneg assemble))
        (norm_nonneg p)) fun f => ?_
    change ‖angularTrace (assemble p.1 f, assemble p.2 f)‖ ≤ _
    refine (angularTrace.le_opNorm _).trans ?_
    rw [mul_assoc ‖angularTrace‖ ‖assemble‖ ‖p‖, mul_assoc ‖angularTrace‖, Prod.norm_def]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply max_le
    · refine ((assemble p.1).le_opNorm f).trans ?_
      exact mul_le_mul_of_nonneg_right ((assemble.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le p) (norm_nonneg _))) (norm_nonneg _)
    · refine ((assemble p.2).le_opNorm f).trans ?_
      exact mul_le_mul_of_nonneg_right ((assemble.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (norm_snd_le p) (norm_nonneg _))) (norm_nonneg _))

theorem jetOp_ae {k d : B} (hd : ∀ t v : ℝ,
    HasDerivAt (fun y => k (y,v)) (d (t,v)) t) (hp : ∀ v : ℝ, k (2 * π, v) = k (0, v))
    (f : LogCircleL2) :
    trace (jetOp (k,d) f) =ᵐ[logCircleMeasure] fun u => integralKernel k f (angle u) := by
  refine angularTrace_ae (f := applyKernel k f) (g := applyKernel d f)
    (integralKernel_deriv hd f) ?_
  change integralKernel k f (2 * π) = integralKernel k f 0
  unfold integralKernel
  simp_rw [hp]

/-! ## Moving target and fixed auxiliary source in the two-angle algebra -/

variable {L : ℝ} {s : ℕ}

private def frozen : C(XY, XY) := ⟨fun x => (x.1, 0), continuous_fst.prodMk continuous_const⟩

private def pull : B →L[ℝ] B :=
  let l : B →ₗ[ℝ] B :=
    { toFun := fun k => k.compContinuous frozen
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  l.mkContinuous 1 (fun k => by
    rw [one_mul]
    exact k.norm_compContinuous_le frozen)

private def freezeJet (p : Jet) : Jet where
  val u := pull (p.val u)
  fst u := pull (p.fst u)
  snd _ := 0
  analytic := (pull.analyticAt _).comp p.analytic
  analytic₁ := (pull.analyticAt _).comp p.analytic₁
  analytic₂ := analyticAt_const
  deriv₁ := by
    filter_upwards [p.deriv₁] with u hu t v
    exact hu t 0
  deriv₂ := Eventually.of_forall fun u t v => hasDerivAt_const v (p.val u (t,0))

private def char (i : Bool) : B :=
  let f : XY → ℂ := fun x => wallPhase (if i then x.1 else x.2)
  have hf : Continuous f := by
    have hc : Continuous wallPhase := continuous_iff_continuousAt.mpr fun x => (wallPhase_analyticAt x).continuousAt
    cases i
    · exact hc.comp continuous_snd
    · exact hc.comp continuous_fst
  have hn (x : XY) : ‖f x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  BoundedContinuousFunction.mkOfBound ⟨_,hf⟩ (1+1)
    (fun x y => (dist_le_norm_add_norm _ _).trans (add_le_add (hn x).le (hn y).le))

private theorem char_deriv (x : ℝ) : HasDerivAt wallPhase (Complex.I * wallPhase x) x := by
  have h := (((hasDerivAt_id' x).ofReal_comp).mul_const Complex.I).cexp
  simp only [Complex.ofReal_one, one_mul] at h
  rw [mul_comm]
  exact h

private def targetPhase : Jet where
  val _ := char true
  fst _ := Complex.I • char true
  snd _ := 0
  analytic := analyticAt_const
  analytic₁ := analyticAt_const
  analytic₂ := analyticAt_const
  deriv₁ := Eventually.of_forall fun _ t _ => char_deriv t
  deriv₂ := Eventually.of_forall fun _ t v => hasDerivAt_const v (wallPhase t)

private def sourcePhase : Jet where
  val _ := char false
  fst _ := 0
  snd _ := Complex.I • char false
  analytic := analyticAt_const
  analytic₁ := analyticAt_const
  analytic₂ := analyticAt_const
  deriv₁ := Eventually.of_forall fun _ t v => hasDerivAt_const t (wallPhase v)
  deriv₂ := Eventually.of_forall fun _ _ v => char_deriv v

private def valueJet (L : ℝ) (s : ℕ) : Jet where
  val u := ModeBanach.ev L 0 s 0 u • (1 : B)
  fst _ := 0
  snd _ := 0
  analytic := ((((ContinuousLinearMap.lsmul ℝ ℂ (E := B)).flip (1 : B)).restrictScalars ℝ).analyticAt _).comp
    ((ModeBanach.ev L 0 s 0).analyticAt _)
  analytic₁ := analyticAt_const
  analytic₂ := analyticAt_const
  deriv₁ := Eventually.of_forall fun u t _ => hasDerivAt_const t (ModeBanach.ev L 0 s 0 u * 1)
  deriv₂ := Eventually.of_forall fun u _ v => hasDerivAt_const v (ModeBanach.ev L 0 s 0 u * 1)

/-- The analytic moving boundary is reconstructed from the extended divided
difference and its value at angle zero. The formula includes t = 0. -/
def targetJet (a : ℝ) (hL : 0 ≤ L) (hs : 4 ≤ s) : Jet :=
  ((freezeJet (dJet a hL hs)).times (targetPhase.plus (Jet.fixed (-1)))).plus
    ((Jet.fixed a).times ((Jet.fixed 1).plus (valueJet L s)))

theorem targetJet_apply (a : ℝ) (hL : 0 ≤ L) (hs : 4 ≤ s) (u : Shape) (t v : ℝ) :
    (targetJet a hL hs).val u (t,v) = recoveredWall a (ModeBanach.ev L 0 s) u t := by
  simp only [targetJet, Jet.times, Jet.plus, Jet.fixed, freezeJet, dJet, targetPhase, valueJet,
    BoundedContinuousFunction.add_apply, BoundedContinuousFunction.mul_apply,
    BoundedContinuousFunction.const_apply, BoundedContinuousFunction.smul_apply]
  change D a hL hs u (t,0) * (wallPhase t + -1) +
    (a : ℂ) * (1 + ModeBanach.ev L 0 s 0 u * 1) = _
  have h := D_wall_mul_sub a hL hs u t 0
  have hz : wallPhase 0 = 1 := by simp [wallPhase]
  rw [hz, sub_eq_add_neg] at h
  rw [h]
  simp only [recoveredWall, hz, mul_one, sub_add_cancel]

def differenceJet (a c : ℝ) (hL : 0 ≤ L) (hs : 4 ≤ s) : Jet :=
  (targetJet a hL hs).plus ((Jet.fixed (-(c : ℂ))).times sourcePhase)

def squareJet (a c : ℝ) (hL : 0 ≤ L) (hs : 4 ≤ s) : Jet :=
  let p := differenceJet a c hL hs
  p.times p.reflect

theorem squareJet_apply (a c : ℝ) (hL : 0 ≤ L) (hs : 4 ≤ s) (u : Shape) (t v : ℝ) :
    (squareJet a c hL hs).val u (t,v) =
      ((‖recoveredWall a (ModeBanach.ev L 0 s) u t - (c:ℂ) * wallPhase v‖ ^ 2 : ℝ) : ℂ) := by
  let z := (targetJet a hL hs).val u (t,v) + (-(c:ℂ)) * wallPhase v
  change z * star z = _
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  unfold z
  rw [targetJet_apply, neg_mul, ← sub_eq_add_neg]

/-! ## Uniform lift of the separated physical kernel -/

/-- The physical kernel as a function of the squared distance. -/
def ofSquare (w : ℂ) : ℂ :=
  (Complex.I / (π:ℂ)) * Complex.log w * WallLayerKernel.J w +
    hankelLogFactor * WallLayerKernel.E w

theorem ofSquare_pos {x : ℝ} (hx : 0 < x) :
    ofSquare (x : ℂ) = physicalH0 (Real.sqrt x) := by
  rw [WallLayerKernel.physical_sqrt hx, ofSquare, Complex.ofReal_log hx.le]

theorem ofSquare_analytic {w : ℂ} (hw : 0 < w.re) : AnalyticAt ℂ ofSquare w := by
  have h := analyticAt_clog (Complex.mem_slitPlane_iff.mpr (Or.inl hw))
  exact ((analyticAt_const.mul h).mul (WallLayerKernel.J_analytic _)).add
    (analyticAt_const.mul (WallLayerKernel.E_analytic _))

open FormalMultilinearSeries BoundedContinuousFunction

private theorem scalar_ball {z : ℝ} {R : ℝ≥0} (hR : 0 < R) (hz : (R:ℝ) < z)
    {f : ℂ → ℂ} (hf : ∀ w : ℂ, 0 < w.re → AnalyticAt ℂ f w) :
    HasFPowerSeriesOnBall f (ofScalars ℂ (taylorCoeff f z)) z R := by
  have hd : DifferentiableOn ℂ f (Metric.closedBall (z:ℂ) (R:ℝ)) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    have h := (Complex.abs_re_le_norm _).trans hw
    rw [Complex.sub_re, Complex.ofReal_re] at h
    exact (hf w (by linarith [(abs_le.mp h).1])).differentiableAt.differentiableWithinAt
  have hb := hd.hasFPowerSeriesOnBall hR
  have hi : HasFPowerSeriesAt f (ofScalars ℂ (taylorCoeff f z)) z :=
    (hf z (by rw [Complex.ofReal_re]; exact lt_trans (by positivity) hz)).hasFPowerSeriesAt
  rw [← hb.hasFPowerSeriesAt.eq_formalMultilinearSeries hi]
  exact hb

private theorem shifted_analytic {z : ℝ} {R : ℝ≥0} (hR : 0 < R) (hz : (R:ℝ) < z)
    {f : ℂ → ℂ} (hf : ∀ w : ℂ, 0 < w.re → AnalyticAt ℂ f w) {k : B}
    (hk : ‖k - const XY (z:ℂ)‖ < (R:ℝ)) : AnalyticAt ℂ (liftLocal f z) k := by
  have he : k - const XY (z:ℂ) ∈ Metric.eball (0:B) (R:ℝ≥0∞) := by
    rwa [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_coe_iff (norm_nonneg _)]
  exact (lift_analytic (scalar_ball hR hz hf) he).comp
    (f := fun w : B => w - const XY (z:ℂ)) (analyticAt_id.sub analyticAt_const)

private theorem shifted_apply {z : ℝ} {R : ℝ≥0} (hR : 0 < R) (hz : (R:ℝ) < z)
    {f : ℂ → ℂ} (hf : ∀ w : ℂ, 0 < w.re → AnalyticAt ℂ f w) {k : B}
    (hk : ‖k - const XY (z:ℂ)‖ < (R:ℝ)) (x : XY) :
    liftLocal f z k x = f (k x) := by
  have he : k - const XY (z:ℂ) ∈ Metric.eball (0:B) (R:ℝ≥0∞) := by
    rwa [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_coe_iff (norm_nonneg _)]
  rw [liftLocal, lift_apply (scalar_ball hR hz hf) he, BoundedContinuousFunction.sub_apply,
    const_apply, add_sub_cancel]

private theorem within_radius {z : ℝ} {R : ℝ≥0} (p : Jet)
    (hp : ‖p.val 0 - const XY (z:ℂ)‖ < (R:ℝ)) :
    ∀ᶠ u in 𝓝 (0:Shape), ‖p.val u - const XY (z:ℂ)‖ < (R:ℝ) :=
  ((p.analytic.continuousAt.sub continuousAt_const).norm).eventually (gt_mem_nhds hp)

/-- An analytic family of squared distances in a disk strictly inside the
right half-plane yields an analytic family of physical kernels. -/
def separatedJet {z : ℝ} {R : ℝ≥0} (hR : 0 < R) (hz : (R:ℝ) < z) (p : Jet)
    (hp : ‖p.val 0 - const XY (z:ℂ)‖ < (R:ℝ)) : Jet :=
  p.compose (liftLocal ofSquare z) (liftLocal (deriv ofSquare) z) ofSquare
    (shifted_analytic hR hz (fun _ => ofSquare_analytic) hp)
    (shifted_analytic hR hz (fun _ hw => (ofSquare_analytic hw).deriv) hp)
    (by
      filter_upwards [within_radius p hp] with u hu x
      have h := (Complex.abs_re_le_norm _).trans_lt
        (((p.val u - const XY (z:ℂ)).norm_coe_le_norm x).trans_lt hu)
      rw [BoundedContinuousFunction.sub_apply, const_apply, Complex.sub_re, Complex.ofReal_re] at h
      refine ⟨shifted_apply hR hz (fun _ => ofSquare_analytic) hu x, ?_⟩
      rw [shifted_apply hR hz (fun _ hw => (ofSquare_analytic hw).deriv) hu x]
      exact (ofSquare_analytic (by linarith [(abs_lt.mp h).1] :
        0 < (p.val u x).re)).differentiableAt.hasDerivAt)

theorem separatedJet_eq {z : ℝ} {R : ℝ≥0} (hR : 0 < R) (hz : (R:ℝ) < z) (p : Jet)
    (hp : ‖p.val 0 - const XY (z:ℂ)‖ < (R:ℝ)) :
    ∀ᶠ u in 𝓝 (0:Shape), ∀ x : XY, ∀ d : ℂ, p.val u x = ((‖d‖ ^ 2 : ℝ) : ℂ) →
      (separatedJet hR hz p hp).val u x = physicalH0 ‖d‖ := by
  filter_upwards [within_radius p hp] with u hu x d hd
  have h := (Complex.abs_re_le_norm _).trans_lt
    (((p.val u - const XY (z:ℂ)).norm_coe_le_norm x).trans_lt hu)
  rw [BoundedContinuousFunction.sub_apply, const_apply, hd, Complex.sub_re,
    Complex.ofReal_re, Complex.ofReal_re] at h
  have hpos : 0 < ‖d‖ ^ 2 := by linarith [(abs_lt.mp h).1]
  change liftLocal ofSquare z (p.val u) x = _
  rw [shifted_apply hR hz (fun _ => ofSquare_analytic) hu x, hd,
    ofSquare_pos hpos, Real.sqrt_sq (norm_nonneg _)]

def sepRadius (a c : ℝ) : ℝ≥0 := (2 * a * c + (a - c) ^ 2 / 2).toNNReal

theorem sepRadius_val {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    (sepRadius a c : ℝ) = 2 * a * c + (a - c) ^ 2 / 2 :=
  Real.coe_toNNReal _ (by positivity)

theorem sepRadius_pos {a c : ℝ} (ha : 0 < a) (hc : 0 < c) : 0 < sepRadius a c := by
  change (0:ℝ) < (sepRadius a c : ℝ)
  rw [sepRadius_val ha hc]
  positivity

theorem sepRadius_lt {a c : ℝ} (hc : 0 < c) (hca : c < a) :
    (sepRadius a c : ℝ) < a ^ 2 + c ^ 2 := by
  rw [sepRadius_val (hc.trans hca) hc]
  nlinarith [sq_pos_of_pos (sub_pos.mpr hca)]

theorem sep_condition {a c : ℝ} (hc : 0 < c) (hca : c < a) {p : Jet}
    (hp : ∀ t v : ℝ, p.val 0 (t,v) =
      ((‖(a : ℂ) * wallPhase t - (c:ℂ) * wallPhase v‖ ^ 2 : ℝ) : ℂ)) :
    ‖p.val 0 - const XY ((a ^ 2 + c ^ 2 : ℝ) : ℂ)‖ < (sepRadius a c : ℝ) := by
  have ha := hc.trans hca
  rw [sepRadius_val ha hc]
  refine lt_of_le_of_lt ?_ (lt_add_of_pos_right _ (half_pos (sq_pos_of_pos (sub_pos.mpr hca))))
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  rintro ⟨t,v⟩
  rw [BoundedContinuousFunction.sub_apply, const_apply, hp, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  have h₁ := norm_sub_norm_le ((a:ℂ) * wallPhase t) ((c:ℂ) * wallPhase v)
  have h₂ := norm_sub_le ((a:ℂ) * wallPhase t) ((c:ℂ) * wallPhase v)
  have h₃ : ∀ x : ℝ, ‖wallPhase x‖ = 1 := Complex.norm_exp_ofReal_mul_I
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hc.le,
    h₃, mul_one] at h₁ h₂
  exact abs_le.mpr ⟨by nlinarith [pow_le_pow_left₀ (sub_nonneg.mpr hca.le) h₁ 2],
    by nlinarith [pow_le_pow_left₀ (norm_nonneg _) h₂ 2]⟩

theorem squareJet_sep {a c : ℝ} (hc : 0 < c) (hca : c < a)
    (hL : 0 ≤ L) (hs : 4 ≤ s) :
    ‖(squareJet a c hL hs).val 0 - const XY ((a ^ 2 + c ^ 2 : ℝ) : ℂ)‖ <
      (sepRadius a c : ℝ) := by
  apply sep_condition hc hca
  intro t v
  rw [squareJet_apply, recoveredWall, map_zero, add_zero, mul_one]

def innerJet (hL : 0 ≤ L) (hs : 4 ≤ s) : Jet :=
  separatedJet (sepRadius_pos besselJ1_first_two.1 WallDiagonal.inner_pos)
    (sepRadius_lt WallDiagonal.inner_pos WallDiagonal.inner_lt) _
    (squareJet_sep WallDiagonal.inner_pos WallDiagonal.inner_lt hL hs)

theorem innerJet_eq (hL : 0 ≤ L) (hs : 4 ≤ s) :
    ∀ᶠ u in 𝓝 (0:Shape), ∀ t v : ℝ, (innerJet hL hs).val u (t,v) =
      physicalH0 ‖recoveredWall besselJ1First (ModeBanach.ev L 0 s) u t -
        ((besselJ1First / 2 : ℝ) : ℂ) * wallPhase v‖ := by
  filter_upwards [separatedJet_eq (sepRadius_pos besselJ1_first_two.1 WallDiagonal.inner_pos)
    (sepRadius_lt WallDiagonal.inner_pos WallDiagonal.inner_lt) _
    (squareJet_sep WallDiagonal.inner_pos WallDiagonal.inner_lt hL hs)] with u hu t v
  exact hu (t,v) _ (squareJet_apply _ _ _ _ _ _ _)

/-! ## The complete operator at the moving wall -/

def wall (L : ℝ) (s : ℕ) (u : Shape) (t : LogTheta) : ℂ :=
  recoveredWall besselJ1First (ModeBanach.ev L 0 s) u (angle t)

def layer (L : ℝ) (s : ℕ) (u : Shape) (f : LogCircleL2) (x : ℂ) : ℂ :=
  layerField logCircleMeasure (wall L s u) (WallDiagonal.outer f) physicalH0 x +
  layerField logCircleMeasure (diskSource 0 (besselJ1First / 2)) (WallDiagonal.inner f)
    physicalH0 x

theorem phase_angle (t : LogTheta) : wallPhase (angle t) = fourier 1 t := by
  have h := CrossDisk.fourier_real_arg 1 (angle t)
  rw [coe_angle, Int.cast_one, mul_one, mul_comm Complex.I] at h
  exact h.symm

theorem wall_zero (L : ℝ) (s : ℕ) : wall L s 0 = diskSource 0 besselJ1First := by
  funext t
  rw [wall, recoveredWall, map_zero, add_zero, mul_one, phase_angle, diskSource, zero_add]

theorem wall_period (a : ℝ) (hL : 0 ≤ L) (hs : 4 ≤ s) (u : Shape) :
    recoveredWall a (ModeBanach.ev L 0 s) u (2 * π) = recoveredWall a (ModeBanach.ev L 0 s) u 0 := by
  have hh := (D_wall_mul_sub a hL hs u (2 * π) 0).symm
  have he : wallPhase (2 * π) = wallPhase 0 := by
    simp [wallPhase, Complex.exp_two_pi_mul_I]
  rw [he, sub_self, mul_zero] at hh
  exact sub_eq_zero.mp hh

def deltaOp (p : Jet) (u : Shape) : LayerOp :=
  jetOp (p.val u - p.val 0, p.fst u - p.fst 0)

theorem deltaOp_analytic (p : Jet) : AnalyticAt ℝ (deltaOp p) 0 := by
    let h : Shape → B × B := fun u => (p.val u - p.val 0, p.fst u - p.fst 0)
    have hh : AnalyticAt ℝ h 0 :=
      (p.analytic.fun_sub (analyticAt_const (v := p.val 0))).prod
        (p.analytic₁.fun_sub (analyticAt_const (v := p.fst 0)))
    have hk : AnalyticAt ℝ (fun t => jetOp t) (h 0) :=
      ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := B × B) (F := LayerOp)
        (jetOp.restrictScalars ℝ) (h 0)
    exact hk.comp hh

theorem deltaOp_zero (p : Jet) : deltaOp p 0 = 0 := by
  rw [deltaOp, sub_self, sub_self]
  exact map_zero jetOp

theorem deltaOp_ae (p : Jet) (hp : ∀ᶠ u in 𝓝 (0:Shape),
    ∀ v : ℝ, p.val u (2 * π,v) = p.val u (0,v)) :
    ∀ᶠ u in 𝓝 (0:Shape), ∀ f : LogCircleL2,
      trace (deltaOp p u f) =ᵐ[logCircleMeasure]
        fun t => integralKernel (p.val u - p.val 0) f (angle t) := by
  filter_upwards [hp, p.deriv₁] with u hu hd f
  exact jetOp_ae (d := p.fst u - p.fst 0)
    (fun t v => (hd t v).sub (p.deriv₁.self_of_nhds t v))
    (fun v => by rw [BoundedContinuousFunction.sub_apply, BoundedContinuousFunction.sub_apply,
      hu, hp.self_of_nhds]) f

def outerJet (hL : 0 ≤ L) (hs : 4 ≤ s) : Jet := wallJet besselJ1First hL hs

def A (hL : 0 ≤ L) (hs : 4 ≤ s) (u : Shape) : LayerOp :=
  WallDiagonal.equiv.toContinuousLinearMap +
    (deltaOp (outerJet hL hs) u).comp WallDiagonal.outer +
    (deltaOp (innerJet hL hs) u).comp WallDiagonal.inner

theorem A_apply (hL : 0 ≤ L) (hs : 4 ≤ s) (u : Shape) (f : LogCircleL2) :
    A hL hs u f = WallDiagonal.equiv f + deltaOp (outerJet hL hs) u (WallDiagonal.outer f) +
      deltaOp (innerJet hL hs) u (WallDiagonal.inner f) := rfl

theorem A_zero (hL : 0 ≤ L) (hs : 4 ≤ s) :
    A hL hs 0 = WallDiagonal.equiv.toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro f
  rw [A_apply, deltaOp_zero, deltaOp_zero, _root_.zero_apply,
    _root_.zero_apply, add_zero, add_zero]
  rfl

private def rightComp (e : LogCircleL2 →L[ℂ] LogCircleL2) : LayerOp →L[ℝ] LayerOp :=
  ((ContinuousLinearMap.compL ℂ LogCircleL2 LogCircleL2 Trace).flip e).restrictScalars ℝ

theorem A_analytic (hL : 0 ≤ L) (hs : 4 ≤ s) : AnalyticAt ℝ (A hL hs) 0 := by
    have h (p : Jet) (e : LogCircleL2 →L[ℂ] LogCircleL2) :
        AnalyticAt ℝ (fun u => (deltaOp p u).comp e) 0 := by
      have hc : AnalyticAt ℝ (fun b : LayerOp => b.comp e) (deltaOp p 0) :=
        ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := LayerOp) (F := LayerOp)
          (rightComp e) (deltaOp p 0)
      exact hc.comp (deltaOp_analytic p)
    have hb : AnalyticAt ℝ (fun _ : Shape => WallDiagonal.equiv.toContinuousLinearMap) 0 :=
      analyticAt_const
    exact (hb.fun_add (h (outerJet hL hs) WallDiagonal.outer)).fun_add
      (h (innerJet hL hs) WallDiagonal.inner)

private theorem old_integrable {a : ℝ} (ha : 0 < a) (x : ℂ) (f : LogCircleL2) :
    Integrable (fun v => f v * physicalH0 ‖x - diskSource 0 a v‖) logCircleMeasure := by
  rw [← Hankel.order_zero_physical]
  exact (Lp.memLp f).integrable_mul ((raw_disk_memLp x 0 ha).const_mul Hankel.prefactor)

/-- The base integral carries the logarithmic singularity. A bounded kernel
difference needs no principal value, including with an L² density. -/
theorem layer_change {a : ℝ} (ha : 0 < a) (x y : ℂ) (src : LogTheta → ℂ) (k : B)
    (t : LogTheta) (h : ∀ v : LogTheta, v ≠ t →
      k (angle t,angle v) = physicalH0 ‖y - src v‖ - physicalH0 ‖x - diskSource 0 a v‖)
    (f : LogCircleL2) :
    layerField logCircleMeasure (diskSource 0 a) f physicalH0 x +
      integralKernel k f (angle t) = layerField logCircleMeasure src f physicalH0 y := by
  unfold layerField integralKernel
  rw [← integral_add (old_integrable ha x f) (integralKernel_int _ _ _)]
  apply integral_congr_ae
  filter_upwards [logCircle_ae_ne t] with v hv
  rw [h v hv]
  ring

theorem outer_change (hL : 0 ≤ L) (hs : 4 ≤ s) :
    ∀ᶠ u in 𝓝 (0:Shape), ∀ (t : LogTheta) (f : LogCircleL2),
      layerField logCircleMeasure (diskSource 0 besselJ1First) f physicalH0
        (diskSource 0 besselJ1First t) +
      integralKernel ((outerJet hL hs).val u - (outerJet hL hs).val 0) f (angle t) =
      layerField logCircleMeasure (wall L s u) f physicalH0 (wall L s u t) := by
  have he := kernel_eq besselJ1_first_two.1 hL hs
  filter_upwards [he] with u hu t f
  refine layer_change besselJ1_first_two.1 _ _ _ _ _ (fun v hv => ?_) _
  have hn : wallPhase (angle t) ≠ wallPhase (angle v) := by
    rw [phase_angle, phase_angle]
    exact fun h => hv (fourier_one_injective h).symm
  rw [BoundedContinuousFunction.sub_apply]
  change kernel _ hL hs u _ - kernel _ hL hs 0 _ = _
  rw [hu _ _ hn, he.self_of_nhds _ _ hn, sub_sub_sub_cancel_right]
  change physicalH0 ‖wall L s u t - wall L s u v‖ - physicalH0 ‖wall L s 0 t - wall L s 0 v‖ = _
  rw [wall_zero]

theorem inner_change (hL : 0 ≤ L) (hs : 4 ≤ s) :
    ∀ᶠ u in 𝓝 (0:Shape), ∀ (t : LogTheta) (f : LogCircleL2),
      layerField logCircleMeasure (diskSource 0 (besselJ1First/2)) f physicalH0
        (diskSource 0 besselJ1First t) +
      integralKernel ((innerJet hL hs).val u - (innerJet hL hs).val 0) f (angle t) =
      layerField logCircleMeasure (diskSource 0 (besselJ1First/2)) f physicalH0 (wall L s u t) := by
  have he := innerJet_eq hL hs
  filter_upwards [he] with u hu t f
  refine layer_change WallDiagonal.inner_pos _ _ _ _ _ (fun v _ => ?_) _
  rw [BoundedContinuousFunction.sub_apply, hu, he.self_of_nhds, phase_angle]
  have hw : recoveredWall besselJ1First (ModeBanach.ev L 0 s) 0 (angle t) =
      diskSource 0 besselJ1First t := congrFun (wall_zero L s) t
  rw [hw]
  simp only [diskSource, zero_add]
  rfl

theorem outer_period (hL : 0 ≤ L) (hs : 4 ≤ s) :
    ∀ᶠ u in 𝓝 (0:Shape), ∀ v : ℝ,
      (outerJet hL hs).val u (2 * π, v) = (outerJet hL hs).val u (0, v) := by
  filter_upwards [kernel_periodic_fst besselJ1_first_two.1 hL hs] with u hu v
  have he := hu v 0
  rw [zero_add] at he
  exact he

theorem inner_period (hL : 0 ≤ L) (hs : 4 ≤ s) :
    ∀ᶠ u in 𝓝 (0:Shape), ∀ v : ℝ,
      (innerJet hL hs).val u (2 * π, v) = (innerJet hL hs).val u (0, v) := by
  filter_upwards [innerJet_eq hL hs] with u hu v
  rw [hu, hu, wall_period _ hL hs]

/-- The analytic operator equals the unregularized physical Dirichlet layer. -/
theorem A_ae (hL : 0 ≤ L) (hs : 4 ≤ s) :
    ∀ᶠ u in 𝓝 (0:Shape), ∀ f : LogCircleL2, trace (A hL hs u f) =ᵐ[logCircleMeasure]
      (fun t => layer L s u f (wall L s u t)) := by
  filter_upwards [outer_change hL hs, inner_change hL hs,
    deltaOp_ae _ (outer_period hL hs), deltaOp_ae _ (inner_period hL hs)]
      with u ho hi h₁ h₂ f
  rw [A_apply]
  refine (CrossDisk.trace_add_ae
    (WallDiagonal.equiv f + deltaOp (outerJet hL hs) u (WallDiagonal.outer f))
    (deltaOp (innerJet hL hs) u (WallDiagonal.inner f))).trans ?_
  filter_upwards [CrossDisk.trace_add_ae (WallDiagonal.equiv f)
    (deltaOp (outerJet hL hs) u (WallDiagonal.outer f)),
    WallDiagonal.equiv_ae f, h₁ (WallDiagonal.outer f), h₂ (WallDiagonal.inner f)]
      with t hsum he houter hinner
  rw [hsum, he, houter, hinner, WallDiagonal.layer, layer, ← ho, ← hi]
  abel

/-! ## Inversion in the Banach algebra at the identity -/

abbrev End := LogCircleL2 →L[ℂ] LogCircleL2
abbrev Response := Trace →L[ℂ] LogCircleL2

def reduced (hL : 0 ≤ L) (hs : 4 ≤ s) (u : Shape) : End :=
  WallDiagonal.equiv.symm.toContinuousLinearMap.comp (A hL hs u)

theorem reduced_zero (hL : 0 ≤ L) (hs : 4 ≤ s) : reduced hL hs 0 = 1 := by
  rw [reduced, A_zero]
  apply ContinuousLinearMap.ext
  intro f
  exact WallDiagonal.equiv.symm_apply_apply f

theorem reduced_analytic (hL : 0 ≤ L) (hs : 4 ≤ s) :
    AnalyticAt ℝ (reduced hL hs) 0 := by
    let m : LayerOp →L[ℝ] End := ((ContinuousLinearMap.compL ℂ LogCircleL2 Trace LogCircleL2)
      WallDiagonal.equiv.symm.toContinuousLinearMap).restrictScalars ℝ
    have hm : AnalyticAt ℝ m (A hL hs 0) :=
      ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := LayerOp) (F := End) m _
    exact hm.comp (A_analytic hL hs)

theorem reduced_unit (hL : 0 ≤ L) (hs : 4 ≤ s) :
    ∀ᶠ u in 𝓝 (0:Shape), IsUnit (reduced hL hs u) := by
  have h : ContinuousAt (fun u => ‖(1:End) - reduced hL hs u‖) 0 :=
    (continuousAt_const.sub (reduced_analytic hL hs).continuousAt).norm
  filter_upwards [h.eventually_lt_const (show ‖(1:End) - reduced hL hs 0‖ < 1 by
    rw [reduced_zero, sub_self, norm_zero]; exact zero_lt_one)] with u hu
  have he : IsUnit ((1:End) - (1 - reduced hL hs u)) :=
    (Units.oneSub (1 - reduced hL hs u) hu).isUnit
  rwa [sub_sub_cancel] at he

/-- Sign convention: A(g) f = -q where q is the incident trace. -/
def response (hL : 0 ≤ L) (hs : 4 ≤ s) (u : Shape) : Response :=
  (Ring.inverse (reduced hL hs u)).comp (-WallDiagonal.equiv.symm.toContinuousLinearMap)

theorem response_analytic (hL : 0 ≤ L) (hs : 4 ≤ s) :
    AnalyticAt ℝ (response hL hs) 0 := by
  have hi : AnalyticAt ℝ Ring.inverse (reduced hL hs 0) :=
    analyticAt_inverse (𝕜 := ℝ) (A := End) (reduced_unit hL hs).self_of_nhds.unit
  have hi' := hi.comp (reduced_analytic hL hs)
  let m : End →L[ℝ] Response := ((ContinuousLinearMap.compL ℂ Trace LogCircleL2 LogCircleL2).flip
    (-WallDiagonal.equiv.symm.toContinuousLinearMap)).restrictScalars ℝ
  have hm : AnalyticAt ℝ m (Ring.inverse (reduced hL hs 0)) :=
    ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := End) (F := Response) m _
  exact AnalyticAt.comp (f := Ring.inverse ∘ reduced hL hs) (x := (0:Shape)) hm hi'

theorem response_iff (hL : 0 ≤ L) (hs : 4 ≤ s) :
    ∀ᶠ u in 𝓝 (0:Shape), ∀ (q : Trace) (f : LogCircleL2),
      A hL hs u f = -q ↔ f = response hL hs u q := by
  filter_upwards [reduced_unit hL hs] with u hu q f
  have hr : A hL hs u f = -q ↔ reduced hL hs u f = -WallDiagonal.equiv.symm q := by
    rw [← WallDiagonal.equiv.symm.injective.eq_iff, map_neg]
    rfl
  rw [hr]
  change reduced hL hs u f = -WallDiagonal.equiv.symm q ↔
    f = Ring.inverse (reduced hL hs u) (-WallDiagonal.equiv.symm q)
  constructor
  · intro h
    rw [← h, ← mul_apply_eq_comp, Ring.inverse_mul_cancel _ hu,
      one_apply_eq_self]
  · intro h
    rw [h, ← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hu,
      one_apply_eq_self]

theorem A_response (hL : 0 ≤ L) (hs : 4 ≤ s) :
    ∀ᶠ u in 𝓝 (0:Shape), ∀ q : Trace, A hL hs u (response hL hs u q) = -q := by
  filter_upwards [response_iff hL hs] with u hu q
  exact (hu q _).mpr rfl

theorem A_injective (hL : 0 ≤ L) (hs : 4 ≤ s) :
    ∀ᶠ u in 𝓝 (0:Shape), Function.Injective (A hL hs u) := by
  filter_upwards [response_iff hL hs] with u hu f g he
  have hg := (hu (-A hL hs u g) g).mp (neg_neg _).symm
  exact ((hu (-A hL hs u g) f).mp (he.trans (neg_neg _).symm)).trans hg.symm

theorem response_zero (hL : 0 ≤ L) (hs : 4 ≤ s) (q : Trace) :
    response hL hs 0 q = -WallDiagonal.equiv.symm q := by
  have h := (A_response hL hs).self_of_nhds q
  rw [A_zero] at h
  apply WallDiagonal.equiv.injective
  rw [map_neg, ContinuousLinearEquiv.apply_symm_apply]
  exact h

/-! ## Real-linear input and the two physical densities -/

theorem wall_eq_y (hL : 0 ≤ L) (hs : 4 ≤ s) :
    wall L s = IncidentWallBasis.y besselJ1First hL hs := by
  funext u t
  have h := IncidentWallBasis.y_real besselJ1First hL hs u (angle t)
  rw [coe_angle, IncidentWallBasis.X_inner besselJ1First hL hs] at h
  exact h.symm

theorem layer_eq (hL : 0 ≤ L) (hs : 4 ≤ s) (u : Shape) (f : LogCircleL2) :
    layer L s u f =
      centerTwoLayers (IncidentWallBasis.y besselJ1First hL hs u)
        (diskSource 0 (besselJ1First/2)) (WallDiagonal.outer f) (WallDiagonal.inner f) := by
  rw [← wall_eq_y hL hs]
  rfl

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def solve (hL : 0 ≤ L) (hs : 4 ≤ s) (input : Shape → V →L[ℝ] Trace)
    (u : Shape) : V →L[ℝ] LogCircleL2 :=
  ((response hL hs u).restrictScalars ℝ).comp (input u)

def first (hL : 0 ≤ L) (hs : 4 ≤ s) (input : Shape → V →L[ℝ] Trace)
    (u : Shape) : V →L[ℝ] LogCircleL2 :=
  (WallDiagonal.outer.restrictScalars ℝ).comp (solve hL hs input u)

def second (hL : 0 ≤ L) (hs : 4 ≤ s) (input : Shape → V →L[ℝ] Trace)
    (u : Shape) : V →L[ℝ] LogCircleL2 :=
  (WallDiagonal.inner.restrictScalars ℝ).comp (solve hL hs input u)

theorem solve_analytic (hL : 0 ≤ L) (hs : 4 ≤ s)
    {input : Shape → V →L[ℝ] Trace} (hi : AnalyticAt ℝ input 0) :
    AnalyticAt ℝ (solve hL hs input) 0 := by
  let m : Response →L[ℝ] Trace →L[ℝ] LogCircleL2 :=
    ContinuousLinearMap.restrictScalarsL ℂ Trace LogCircleL2 ℝ ℝ
  have hm := ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := Response)
    (F := Trace →L[ℝ] LogCircleL2) m (response hL hs 0)
  have h := hm.comp (response_analytic hL hs)
  exact ((ContinuousLinearMap.compL ℝ V Trace LogCircleL2).analyticAt_bilinear _).comp₂ h hi

theorem first_analytic (hL : 0 ≤ L) (hs : 4 ≤ s)
    {input : Shape → V →L[ℝ] Trace} (hi : AnalyticAt ℝ input 0) :
    AnalyticAt ℝ (first hL hs input) 0 :=
  (((ContinuousLinearMap.compL ℝ V LogCircleL2 LogCircleL2)
    (WallDiagonal.outer.restrictScalars ℝ)).analyticAt _).comp (solve_analytic hL hs hi)

theorem second_analytic (hL : 0 ≤ L) (hs : 4 ≤ s)
    {input : Shape → V →L[ℝ] Trace} (hi : AnalyticAt ℝ input 0) :
    AnalyticAt ℝ (second hL hs input) 0 :=
  (((ContinuousLinearMap.compL ℝ V LogCircleL2 LogCircleL2)
    (WallDiagonal.inner.restrictScalars ℝ)).analyticAt _).comp (solve_analytic hL hs hi)

theorem solve_eq (hL : 0 ≤ L) (hs : 4 ≤ s) (input : Shape → V →L[ℝ] Trace) :
    ∀ᶠ u in 𝓝 (0:Shape), ∀ v : V,
      A hL hs u (solve hL hs input u v) = -(input u v) := by
  filter_upwards [A_response hL hs] with u hu v
  exact hu _

theorem trace_neg_ae (q : Trace) :
    trace (-q) =ᵐ[logCircleMeasure] fun t => -trace q t := by
  filter_upwards [Lp.coeFn_neg q.2.val.1] with t ht
  change -q.1 + (-q.2.val.1 : LogCircleL2) t = -(q.1 + q.2.val.1 t)
  rw [ht, Pi.neg_apply, neg_add]

theorem solve_layer_ae (hL : 0 ≤ L) (hs : 4 ≤ s) (input : Shape → V →L[ℝ] Trace) :
    ∀ᶠ u in 𝓝 (0:Shape), ∀ v : V,
      (fun t => centerTwoLayers (IncidentWallBasis.y besselJ1First hL hs u)
        (diskSource 0 (besselJ1First/2)) (first hL hs input u v) (second hL hs input u v)
        (IncidentWallBasis.y besselJ1First hL hs u t))
        =ᵐ[logCircleMeasure] (fun t => -trace (input u v) t) := by
  filter_upwards [A_ae hL hs, solve_eq hL hs input] with u ha he v
  have h := ha (solve hL hs input u v)
  rw [he, layer_eq hL hs, wall_eq_y hL hs] at h
  refine h.symm.trans ?_
  exact trace_neg_ae (input u v)

/-- One fixed positive radius works for both Lipschitz and both uniform
operator bounds. This is the same interface as the array return estimate. -/
theorem returnData (hL : 0 ≤ L) (hs : 4 ≤ s)
    {input : Shape → V →L[ℝ] Trace} (hi : AnalyticAt ℝ input 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ C D W : ℝ≥0,
      CenterReturnData (Metric.closedBall (0:Shape) r) (2*besselJ1First)
        (IncidentWallBasis.y besselJ1First hL hs) (diskSource 0 (besselJ1First/2))
        (first hL hs input) (second hL hs input) C D W :=
  centerReturnData_of_analytic besselJ1_first_two.1 hL hs
    (first_analytic hL hs hi) (second_analytic hL hs hi)

/-! ## Pointwise boundary equation and outgoing realization -/

theorem layer_continuous (hL : 0 ≤ L) (hs : 4 ≤ s) :
    ∀ᶠ u in 𝓝 (0:Shape), ∀ f : LogCircleL2, Continuous (layer L s u f) := by
  filter_upwards [IncidentWallBasis.eventually_defect_lt hL s zero_lt_one] with u hu f
  obtain ⟨κ, hκ, hκ'⟩ := IncidentWallBasis.exists_y_lower besselJ1_first_two.1 hL hs hu
  rw [layer_eq hL hs]
  exact centerTwoLayers_continuous_global (IncidentWallBasis.y_continuous _ _ _ _) hκ hκ'
    WallDiagonal.inner_pos _ _

theorem response_pointwise (hL : 0 ≤ L) (hs : 4 ≤ s) :
    ∀ᶠ u in 𝓝 (0:Shape), ∀ (q : Trace) (v : LogTheta → ℂ), Continuous v →
      trace q =ᵐ[logCircleMeasure] v →
      ∀ t, v t + layer L s u (response hL hs u q) (wall L s u t) = 0 := by
  filter_upwards [A_ae hL hs, A_response hL hs, layer_continuous hL hs]
    with u ha hr hc q v hv hq
  have h := ha (response hL hs u q)
  rw [hr] at h
  have hw : Continuous (wall L s u) := by
    rw [wall_eq_y hL hs]
    exact IncidentWallBasis.y_continuous _ _ _ _
  have hneg := trace_neg_ae q
  have he : (fun t => v t + layer L s u (response hL hs u q) (wall L s u t))
      =ᵐ[logCircleMeasure] (fun _ => (0:ℂ)) := by
    filter_upwards [h, hq, hneg] with t ht hqt hn
    rw [← ht, hn, hqt, add_neg_cancel]
  exact fun t => congrFun (Measure.eq_of_ae_eq (μ := logCircleMeasure) he
    (hv.add ((hc _).comp hw)) continuous_const) t

def far (hL : 0 ≤ L) (hs : 4 ≤ s) (u : Shape) (f : LogCircleL2) : Field :=
  centerTwoLayersFar (IncidentWallBasis.y besselJ1First hL hs u)
    (diskSource 0 (besselJ1First / 2)) (WallDiagonal.outer f) (WallDiagonal.inner f)

theorem layer_radiator (hL : 0 ≤ L) (hs : 4 ≤ s) :
    ∀ᶠ u in 𝓝 (0:Shape), ∀ (f : LogCircleL2) (H : Set ℂ), Jordan H →
      frontier H = range (recoveredWall besselJ1First (ModeBanach.ev L 0 s) u) →
      Radiator 1 H (layer L s u f) (far hL hs u f) := by
  filter_upwards [IncidentWallBasis.eventually_centerTwoLayers_radiator_jordan
    besselJ1_first_two.1 hL hs] with u hu f H hH hw
  rw [layer_eq hL hs]
  exact hu _ _ _ hH hw

end FPW.WallSolve
