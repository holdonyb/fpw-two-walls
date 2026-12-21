import FPW.WallLayerKernel
import FPW.WallEndpointShape
import FPW.CenterSampling
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Actual layer potentials evaluated on a separated end circle

The logarithm is taken in two pieces. At the reference concentric circles
we sum powers of the single relative Fourier mode. For the perturbation
we use a local power series at zero. This works for the rescaled Sobolev
algebra even when the norm of the multiplicative identity is large.
-/

noncomputable section
namespace FPW.RemoteLayer

open Filter Complex FormalMultilinearSeries WallLayerKernel
open scoped Real Topology ENNReal NNReal ComplexConjugate

section Series

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

theorem major_radius {c : ℕ → ℂ} (hc : Majorized c) (A : Type*) [NormedCommRing A]
    [NormedAlgebra ℂ A] : (ofScalars A c).radius = ⊤ := by
  refine radius_eq_top_of_summable_norm _ fun r ↦ ?_
  have hs := (ofScalars ℂ c).summable_norm_mul_pow (r := r) (by rw [hc.radius ℂ]; simp)
  refine Summable.of_norm_bounded_eventually hs ?_
  filter_upwards [eventually_cofinite_ne 0] with n hn
  rw [norm_mul, norm_norm, norm_pow, NNReal.norm_eq, ofScalars_norm ℂ c n]
  exact mul_le_mul_of_nonneg_right (ofScalars_norm_le A c n (Nat.pos_of_ne_zero hn)) (by positivity)

theorem major_analytic {c : ℕ → ℂ} (hc : Majorized c) (w : A) :
    AnalyticAt ℂ (ofScalarsSum c) w := by
  exact FormalMultilinearSeries.analyticOnNhd (p := ofScalars A c) w
    (by rw [major_radius hc A]; simp)

theorem major_eval {c : ℕ → ℂ} (hc : Majorized c) (w : A) (φ : A →ₐ[ℂ] ℂ) :
    φ (ofScalarsSum c w) = ofScalarsSum c (φ w) := by
  have hs : HasSum (fun n => c n • w ^ n) (ofScalarsSum c w) := by
    simpa only [ofScalars_apply_eq, ofScalarsSum] using (ofScalars A c).hasSum
      (x := w) (by rw [major_radius hc A]; simp)
  have ht : HasSum (fun n => φ (c n • w ^ n)) (φ (ofScalarsSum c w)) :=
    φ.toContinuousLinearMap.hasSum hs
  apply ht.unique
  simpa only [map_smul, map_pow] using hc.hasSum (φ w)

def invCoeff (n : ℕ) := (n : ℂ)⁻¹

theorem invCoeff_bound (n : ℕ) : ‖invCoeff n‖ ≤ 1 := by
  rcases n.eq_zero_or_pos with h | h
  · simp [invCoeff, h]
  rw [invCoeff, norm_inv, Complex.norm_natCast]
  exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr h)

theorem small_radius (A : Type*) [NormedCommRing A] [NormedAlgebra ℂ A] :
    0 < (ofScalars A invCoeff).radius := by
  let r : ℝ≥0 := 1 / 2
  have hr : 0 < (r : ℝ≥0∞) := by unfold r; positivity
  refine hr.trans_le (le_radius_of_summable_norm _ ?_)
  have hs : Summable fun n : ℕ => (r : ℝ) ^ n :=
    summable_geometric_of_lt_one r.coe_nonneg (by norm_num [r])
  refine Summable.of_norm_bounded_eventually hs ?_
  filter_upwards [eventually_cofinite_ne 0] with n hn
  rw [norm_mul, norm_norm, norm_pow, NNReal.norm_eq]
  exact mul_le_of_le_one_left (by positivity)
    ((ofScalars_norm_le A invCoeff n (Nat.pos_of_ne_zero hn)).trans (invCoeff_bound n))

def negLog (z : A) : A := ofScalarsSum invCoeff z

theorem negLog_analytic_zero : AnalyticAt ℂ (negLog : A → A) 0 :=
  FormalMultilinearSeries.analyticOnNhd (p := ofScalars A invCoeff) 0
    (Metric.mem_eball_self (small_radius A))

def geom (z : A) := ∑' n : ℕ, z ^ n

theorem geom_eval {z : A} (hs : Summable fun n : ℕ => ‖z ^ n‖)
    (φ : A →ₐ[ℂ] ℂ) (hφ : ‖φ z‖ < 1) : φ (geom z) = (1 - φ z)⁻¹ := by
  have ht : HasSum (fun n : ℕ => φ (z ^ n)) (φ (geom z)) :=
    φ.toContinuousLinearMap.hasSum hs.of_norm.hasSum
  apply ht.unique
  simpa only [map_pow] using hasSum_geometric_of_norm_lt_one hφ

theorem negLog_eval {z : A} (hs : Summable fun n : ℕ => ‖z ^ n‖)
    (φ : A →ₐ[ℂ] ℂ) (hφ : ‖φ z‖ < 1) : φ (negLog z) = -Complex.log (1 - φ z) := by
  have hu : Summable fun n : ℕ => invCoeff n • z ^ n := by
    refine Summable.of_norm_bounded hs fun n => ?_
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (invCoeff_bound n)
  have ht : HasSum (fun n : ℕ => φ (invCoeff n • z ^ n)) (φ (negLog z)) := by
    rw [negLog, ofScalars_sum_eq]
    exact φ.toContinuousLinearMap.hasSum hu.hasSum
  apply ht.unique
  simpa only [map_smul, map_pow, invCoeff, smul_eq_mul, div_eq_inv_mul] using
    Complex.hasSum_taylorSeries_neg_log hφ

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
theorem norm_series {z : A} (hz : ‖z‖ < 1) :
    Summable fun n : ℕ => ‖z ^ n‖ := by
  refine Summable.of_norm_bounded_eventually
    (summable_geometric_of_lt_one (norm_nonneg _) hz) ?_
  filter_upwards [eventually_cofinite_ne 0] with n hn
  rw [norm_norm]
  exact norm_pow_le' z (Nat.pos_of_ne_zero hn)

end Series

section Kernel

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- Reference geometry uses `Z = r/R exp(i(ψ-θ))` and `U = exp(-iθ)/R`. -/
structure Reference (A : Type*) [NormedCommRing A] [NormedSpace ℝ A] where
  R : ℝ
  D : A
  U : A
  Z : A
  reflect : A →L[ℝ] A

namespace Reference

variable (p : Reference A)

def small (x : A) : A := (p.D - x) * p.U * geom p.Z

def phaseLog (x : A) : A := negLog p.Z + negLog (p.small x)

def logNorm (x : A) : A :=
  algebraMap ℂ A (Real.log p.R : ℂ) -
    algebraMap ℂ A (1 / 2) * (p.phaseLog x + p.reflect (p.phaseLog x))

def kernel (x : A) : A :=
  algebraMap ℂ A hankelLogFactor *
    (ofScalarsSum jCoeff (x * p.reflect x) * p.logNorm x +
      ofScalarsSum eCoeff (x * p.reflect x))

omit [CompleteSpace A] in
theorem small_analytic : AnalyticAt ℝ p.small p.D :=
  ((analyticAt_const.sub analyticAt_id).mul analyticAt_const).mul analyticAt_const

omit [CompleteSpace A] in
theorem small_zero : p.small p.D = 0 := by simp [small]

theorem phaseLog_analytic : AnalyticAt ℝ p.phaseLog p.D := by
  have hl : AnalyticAt ℂ negLog (p.small p.D) := by rw [small_zero]; exact negLog_analytic_zero
  exact analyticAt_const.add ((hl.restrictScalars (𝕜 := ℝ)).comp p.small_analytic)

theorem logNorm_analytic : AnalyticAt ℝ p.logNorm p.D :=
  analyticAt_const.sub (analyticAt_const.mul (p.phaseLog_analytic.add
    ((p.reflect.analyticAt _).comp p.phaseLog_analytic)))

theorem kernel_analytic : AnalyticAt ℝ p.kernel p.D := by
  have hm : AnalyticAt ℝ (fun x : A ↦ x * p.reflect x) p.D :=
    analyticAt_id.mul (p.reflect.analyticAt _)
  have hj := ((major_analytic jCoeff_majorized (p.D * p.reflect p.D)).restrictScalars
    (𝕜 := ℝ)).comp (f := fun x : A ↦ x * p.reflect x) hm
  have he := ((major_analytic eCoeff_majorized (p.D * p.reflect p.D)).restrictScalars
    (𝕜 := ℝ)).comp (f := fun x : A ↦ x * p.reflect x) hm
  exact analyticAt_const.mul ((hj.mul p.logNorm_analytic).add he)

def Close (x : A) := ‖p.small x‖ < 1 ∧ ‖p.small x‖ * ‖(1 : A)‖ < 1

omit [CompleteSpace A] in
theorem eventually_close : ∀ᶠ x in 𝓝 p.D, p.Close x := by
  have ht := p.small_analytic.continuousAt.tendsto.norm
  have h : Tendsto (fun x ↦ ‖p.small x‖) (𝓝 p.D) (𝓝 0) := by
    rwa [small_zero, norm_zero] at ht
  exact (h.eventually_lt_const zero_lt_one).and
    ((h.mul_const ‖(1 : A)‖).eventually_lt_const (by simp : 0 * ‖(1 : A)‖ < 1))

private theorem factor_scalar {u d z x : ℂ} {R : ℝ} (hu : ‖u‖ = R⁻¹)
    (hd : d * u = 1 - z) (hz : ‖z‖ < 1) (hR : 0 < R)
    (hw : ‖(d - x) * u * (1 - z)⁻¹‖ < 1) :
    0 < ‖x‖ ∧ Real.log ‖x‖ = Real.log R + Real.log ‖1 - z‖ +
      Real.log ‖1 - (d - x) * u * (1 - z)⁻¹‖ := by
  let w := (d - x) * u * (1 - z)⁻¹
  have hz' : 1 - z ≠ 0 := sub_ne_zero.mpr (by intro e; rw [← e, norm_one] at hz; exact lt_irrefl _ hz)
  have hw' : 1 - w ≠ 0 := sub_ne_zero.mpr (by
    intro e
    change ‖w‖ < 1 at hw
    rw [← e, norm_one] at hw
    exact lt_irrefl _ hw)
  have he : x * u = (1 - z) * (1 - w) := by
    unfold w
    rw [mul_sub, mul_one, ← mul_assoc, mul_comm (1 - z) ((d - x) * u),
      mul_inv_cancel_right₀ hz', sub_mul, hd]
    ring
  have hnorm := congrArg norm he
  rw [norm_mul, norm_mul, hu, ← div_eq_mul_inv] at hnorm
  have hval := (div_eq_iff hR.ne').mp hnorm
  rw [hval]
  have hp := norm_pos_iff.mpr hz'
  have hq := norm_pos_iff.mpr hw'
  refine ⟨mul_pos (mul_pos hp hq) hR, ?_⟩
  rw [Real.log_mul (mul_pos hp hq).ne' hR.ne', Real.log_mul hp.ne' hq.ne']
  change _ = Real.log R + Real.log ‖1 - z‖ + Real.log ‖1 - w‖
  ring

theorem kernel_eval {x : A} (hx : p.Close x) (hR : 0 < p.R)
    (hs : Summable fun n : ℕ => ‖p.Z ^ n‖) (φ : A →ₐ[ℂ] ℂ)
    (hc : ∀ y, φ (p.reflect y) = conj (φ y))
    (hu : ‖φ p.U‖ = p.R⁻¹) (hd : φ p.D * φ p.U = 1 - φ p.Z)
    (hz : ‖φ p.Z‖ < 1) :
    0 < ‖φ x‖ ∧ φ (p.kernel x) = physicalH0 ‖φ x‖ := by
  have hw : ‖φ (p.small x)‖ < 1 :=
    (AlgHom.norm_apply_le_self_mul_norm_one φ _).trans_lt hx.2
  have hsm : φ (p.small x) = (φ p.D - φ x) * φ p.U * (1 - φ p.Z)⁻¹ := by
    rw [small, map_mul, map_mul, map_sub, geom_eval hs φ hz]
  obtain ⟨hp, hl⟩ := factor_scalar (x := φ x) hu hd hz hR (by rwa [← hsm])
  rw [← hsm] at hl
  have hphase : (φ (p.phaseLog x)).re = -Real.log ‖1 - φ p.Z‖ -
      Real.log ‖1 - φ (p.small x)‖ := by
    rw [phaseLog, map_add, negLog_eval hs φ hz, negLog_eval (norm_series hx.1) φ hw,
      add_re, neg_re, neg_re, Complex.log_re, Complex.log_re]
    rfl
  have he : φ (p.logNorm x) = (Real.log ‖φ x‖ : ℂ) := by
    rw [logNorm, map_sub, map_mul, φ.commutes, φ.commutes, map_add, hc,
      Complex.add_conj, hphase, hl]
    simp only [show ∀ z : ℂ, algebraMap ℂ ℂ z = z from fun _ ↦ rfl]
    push_cast
    ring
  have hsq : φ (x * p.reflect x) = (‖φ x‖ : ℂ) ^ 2 := by
    rw [map_mul, hc, Complex.mul_conj, Complex.normSq_eq_norm_sq, ofReal_pow]
  refine ⟨hp, ?_⟩
  rw [kernel, map_mul, φ.commutes, map_add, map_mul, major_eval jCoeff_majorized,
    major_eval eCoeff_majorized, hsq, he, physical_split hp]
  rfl

end Reference
end Kernel

section Integration

open MeasureTheory BoundedContinuousFunction

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
  [SecondCountableTopology α] {μ : Measure α} [IsFiniteMeasure μ]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]

def integrate (f : α →ᵇ A) (ρ : Lp ℂ 2 μ) : A := ∫ t, ρ t • f t ∂μ

theorem integrable (f : α →ᵇ A) (ρ : Lp ℂ 2 μ) :
    Integrable (fun t ↦ ρ t • f t) μ :=
  ((Lp.memLp ρ).integrable (by norm_num)).smul_bdd ‖f‖
    f.continuous.aestronglyMeasurable (Eventually.of_forall f.norm_coe_le_norm)

theorem integrate_bound (f : α →ᵇ A) (ρ : Lp ℂ 2 μ) :
    ‖integrate f ρ‖ ≤ Real.sqrt (μ.real Set.univ) * ‖f‖ * ‖ρ‖ := by
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi := ((Lp.memLp ρ).integrable (by norm_num)).norm
  calc
    _ ≤ ∫ t, ‖ρ t‖ * ‖f‖ ∂μ := by
      refine integral_mono (integrable f ρ).norm (hi.mul_const _) ?_
      intro t
      change ‖ρ t • f t‖ ≤ ‖ρ t‖ * ‖f‖
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm t) (norm_nonneg _)
    _ ≤ _ := by
      rw [integral_mul_const, mul_right_comm (Real.sqrt _)]
      exact mul_le_mul_of_nonneg_right (HankelArray.center_density_L1 ρ) (norm_nonneg _)

theorem integrate_add (f g : α →ᵇ A) (ρ : Lp ℂ 2 μ) :
    integrate (f + g) ρ = integrate f ρ + integrate g ρ := by
  rw [integrate, integrate, integrate, ← integral_add (integrable f ρ) (integrable g ρ)]
  exact integral_congr_ae (Eventually.of_forall fun t ↦ smul_add (ρ t) (f t) (g t))

omit [OpensMeasurableSpace α] [SecondCountableTopology α] [IsFiniteMeasure μ] in
theorem integrate_smul (c : ℂ) (f : α →ᵇ A) (ρ : Lp ℂ 2 μ) :
    integrate (c • f) ρ = c • integrate f ρ := by
  rw [integrate, integrate, ← integral_smul]
  exact integral_congr_ae (Eventually.of_forall fun t ↦ smul_comm (ρ t) c (f t))

theorem integrate_add_right (f : α →ᵇ A) (ρ σ : Lp ℂ 2 μ) :
    integrate f (ρ + σ) = integrate f ρ + integrate f σ := by
  rw [integrate, integrate, integrate, ← integral_add (integrable f ρ) (integrable f σ)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add ρ σ] with t ht
  rw [ht, Pi.add_apply, add_smul]

omit [OpensMeasurableSpace α] [SecondCountableTopology α] [IsFiniteMeasure μ] in
theorem integrate_smul_right (c : ℂ) (f : α →ᵇ A) (ρ : Lp ℂ 2 μ) :
    integrate f (c • ρ) = c • integrate f ρ := by
  rw [integrate, integrate, ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c ρ] with t ht
  rw [ht, Pi.smul_apply, smul_eq_mul, mul_smul]

def integrateCLM (μ : Measure α) [IsFiniteMeasure μ] :
    (α →ᵇ A) →L[ℂ] Lp ℂ 2 μ →L[ℂ] A :=
  (LinearMap.mk₂ ℂ integrate integrate_add integrate_smul integrate_add_right integrate_smul_right
    ).mkContinuous₂ (Real.sqrt (μ.real Set.univ)) integrate_bound

variable [CompleteSpace A]

theorem integrate_eval (f : α →ᵇ A) (ρ : Lp ℂ 2 μ) (L : A →L[ℂ] ℂ) :
    L (integrateCLM μ f ρ) = ∫ t, ρ t * L (f t) ∂μ := by
  change L (∫ t, ρ t • f t ∂μ) = _
  rw [← L.integral_comp_comm (integrable f ρ)]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ map_smul L _ _)

end Integration

section Circles

open BoundedContinuousFunction EndpointAlg
variable {α : Type*} [TopologicalSpace α] {q : ℕ} [NeZero q]

abbrev Bundle (α : Type*) [TopologicalSpace α] (q : ℕ) := α →ᵇ EndpointAlg q

def constant (α : Type*) [TopologicalSpace α] (q : ℕ) [NeZero q] :
    EndpointAlg q →L[ℂ] Bundle α q :=
  (show EndpointAlg q →ₗ[ℂ] Bundle α q from
    { toFun := BoundedContinuousFunction.const α
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }).mkContinuous 1
      (fun u ↦ by rw [one_mul]; exact norm_const_le u)

def liftPoint (q : ℕ) [NeZero q] : ℂ →L[ℂ] EndpointAlg q :=
  (Algebra.linearMap ℂ (EndpointAlg q)).mkContinuous ‖(1 : EndpointAlg q)‖ (by
    intro z
    change ‖algebraMap ℂ (EndpointAlg q) z‖ ≤ _
    rw [Algebra.algebraMap_eq_smul_one, norm_smul, mul_comm])

def source (q : ℕ) [NeZero q] : (α →ᵇ ℂ) →L[ℂ] Bundle α q :=
  (liftPoint q).compLeftContinuousBounded α

def distance (X : EndpointAlg q) (Y : α →ᵇ ℂ) : Bundle α q :=
  constant α q X - source q Y

def atPoint (q : ℕ) [NeZero q] (θ : ℝ) (t : α) : Bundle α q →ₐ[ℂ] ℂ where
  toFun f := eval q θ (f t)
  map_one' := map_one (eval q θ)
  map_zero' := map_zero (eval q θ)
  map_add' _ _ := map_add (eval q θ) _ _
  map_mul' _ _ := map_mul (eval q θ) _ _
  commutes' := (eval q θ).commutes

theorem distance_eval (X : EndpointAlg q) (Y : α →ᵇ ℂ) (θ : ℝ) (t : α) :
    atPoint q θ t (distance X Y) = eval q θ X - Y t := by
  change eval q θ (X - algebraMap ℂ (EndpointAlg q) (Y t)) = _
  rw [map_sub, (eval q θ).commutes]
  rfl

theorem distance_analytic {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {X : G → EndpointAlg q} {Y : G → α →ᵇ ℂ} {g : G}
    (hx : AnalyticAt ℝ X g) (hy : AnalyticAt ℝ Y g) :
    AnalyticAt ℝ (fun h ↦ distance (X h) (Y h)) g :=
  ((((constant α q).restrictScalars ℝ).analyticAt _).comp hx).sub
    ((((source q).restrictScalars ℝ).analyticAt _).comp hy)

def reference (q : ℕ) [NeZero q] (R : ℝ) (Y : α →ᵇ ℂ) : Reference (Bundle α q) where
  R := R
  D := distance (mode q 1 R) Y
  U := constant α q (mode q (-1) (R : ℂ)⁻¹)
  Z := source q Y * constant α q (mode q (-1) (R : ℂ)⁻¹)
  reflect := (conjugate q).compLeftContinuousBounded α

variable {R : ℝ} {Y : α →ᵇ ℂ}

theorem referenceZ_apply (q : ℕ) [NeZero q] (R : ℝ) (Y : α →ᵇ ℂ) (t : α) :
    (reference q R Y).Z t = mode q (-1) (Y t * (R : ℂ)⁻¹) := by
  change algebraMap ℂ (EndpointAlg q) (Y t) * mode q (-1) (R : ℂ)⁻¹ = _
  rw [algebraMap_eq_mode, mode_mul_mode, zero_add]

theorem referenceZ_norm (q : ℕ) [NeZero q] (h : ‖Y‖ < R) (n : ℕ) :
    ‖(reference q R Y).Z ^ n‖ ≤ factor q * (stripBracket n ^ q * (‖Y‖ / R) ^ n) := by
  have hp : 0 < R := (norm_nonneg _).trans_lt h
  have hf := factor_pos q
  have hn := stripBracket_nonneg n
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr ?_
  intro t
  rw [BoundedContinuousFunction.pow_apply, referenceZ_apply, mode_pow, norm_mode,
    norm_pow, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hp.le,
    mul_neg, mul_one, div_eq_mul_inv]
  have he : stripBracket (-(n : ℤ)) = stripBracket n := by
    simp only [stripBracket, stripFreq_eq, Int.cast_neg, abs_neg]
  rw [he]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (Y.norm_coe_le_norm t) (by positivity)) n)
    (pow_nonneg hn _)) hf.le

private theorem bracket_le {n : ℕ} (hn : 0 < n) : stripBracket n ≤ 2 * (n : ℝ) := by
  rw [stripBracket, stripFreq_eq, sq_abs, Int.cast_natCast]
  have h : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · nlinarith

theorem referenceZ_summable (q : ℕ) [NeZero q] (h : ‖Y‖ < R) :
    Summable fun n : ℕ ↦ ‖(reference q R Y).Z ^ n‖ := by
  have hp : 0 < R := (norm_nonneg _).trans_lt h
  have hr : ‖‖Y‖ / R‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖Y‖ / R)]
    exact (div_lt_one hp).mpr h
  refine Summable.of_norm_bounded_eventually
    ((summable_pow_mul_geometric_of_norm_lt_one q hr).mul_left (factor q * 2 ^ q)) ?_
  filter_upwards [eventually_cofinite_ne 0] with n hn
  rw [norm_norm]
  apply (referenceZ_norm q h n).trans
  rw [mul_assoc (factor q), ← mul_assoc ((2 : ℝ) ^ q), ← mul_pow]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (stripBracket_nonneg _) (bracket_le (Nat.pos_of_ne_zero hn)) q)
    (by positivity)) (factor_pos q).le

theorem referenceD_eval (q : ℕ) [NeZero q] (h : ‖Y‖ < R) (θ : ℝ) (t : α) :
    atPoint q θ t (reference q R Y).D * atPoint q θ t (reference q R Y).U =
      1 - atPoint q θ t (reference q R Y).Z := by
  have hp : 0 < R := (norm_nonneg _).trans_lt h
  have hr : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  change eval q θ (mode q 1 R - algebraMap ℂ (EndpointAlg q) (Y t)) *
    eval q θ (mode q (-1) (R : ℂ)⁻¹) =
      1 - eval q θ (algebraMap ℂ (EndpointAlg q) (Y t) * mode q (-1) (R : ℂ)⁻¹)
  rw [← map_mul, sub_mul, mode_unit q 1 hr, map_sub, map_one]

theorem kernel_distance_eval (q : ℕ) [NeZero q] (h : ‖Y‖ < R) {X : EndpointAlg q}
    {V : α →ᵇ ℂ} (hx : (reference q R Y).Close (distance X V)) (θ : ℝ) (t : α) :
    0 < ‖eval q θ X - V t‖ ∧
    eval q θ ((reference q R Y).kernel (distance X V) t) = physicalH0 ‖eval q θ X - V t‖ := by
  have hp : 0 < R := (norm_nonneg _).trans_lt h
  have hu : ‖atPoint q θ t (reference q R Y).U‖ = R⁻¹ := by
    change ‖eval q θ (mode q (-1) (R : ℂ)⁻¹)‖ = _
    rw [eval_mode, norm_mul, norm_phase, mul_one, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hp.le]
  have hz : ‖atPoint q θ t (reference q R Y).Z‖ < 1 := by
    change ‖eval q θ ((reference q R Y).Z t)‖ < 1
    rw [referenceZ_apply, eval_mode, norm_mul, norm_phase, mul_one, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg hp.le, ← div_eq_mul_inv]
    exact (div_lt_one hp).mpr ((Y.norm_coe_le_norm t).trans_lt h)
  have he := (reference q R Y).kernel_eval hx hp (referenceZ_summable q h)
    (atPoint q θ t) (fun u ↦ eval_conjugate q θ (u t)) hu (referenceD_eval q h θ t) hz
  rw [distance_eval] at he
  exact he

end Circles

section Actual

open MeasureTheory BoundedContinuousFunction EndpointAlg

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
  [SecondCountableTopology α]

abbrev Inputs (q : ℕ) (μ : Measure α) := EndpointAlg q × (α →ᵇ ℂ) × Lp ℂ 2 μ

def layer (q : ℕ) [NeZero q] (μ : Measure α) [IsFiniteMeasure μ]
    (R : ℝ) (Y : α →ᵇ ℂ) (p : Inputs q μ) : EndpointAlg q :=
  integrateCLM μ ((reference q R Y).kernel (distance p.1 p.2.1)) p.2.2

variable {μ : Measure α} [IsFiniteMeasure μ] {R : ℝ} {Y : α →ᵇ ℂ}

omit [OpensMeasurableSpace α] [SecondCountableTopology α] [IsFiniteMeasure μ] in
theorem input_analytic (q : ℕ) [NeZero q] (p : Inputs q μ) :
    AnalyticAt ℝ (fun t : Inputs q μ ↦ distance t.1 t.2.1) p :=
  distance_analytic ((ContinuousLinearMap.fst ℝ _ _).analyticAt p)
    (((ContinuousLinearMap.fst ℝ _ _).analyticAt p.2).comp
      ((ContinuousLinearMap.snd ℝ _ _).analyticAt p))

/-- The analytic map is joint in the target contour, source locations and density.
It represents the physical layer throughout a neighborhood of the reference data. -/
theorem layer_analytic (q : ℕ) [NeZero q] (_h : ‖Y‖ < R) (ρ : Lp ℂ 2 μ) :
    AnalyticAt ℝ (layer q μ R Y) (mode q 1 R, Y, ρ) := by
  let p : Inputs q μ := (mode q 1 R, Y, ρ)
  have hd := input_analytic q p
  have hk := (reference q R Y).kernel_analytic.comp
    (f := fun t : Inputs q μ ↦ distance t.1 t.2.1) (x := p) hd
  have ht : AnalyticAt ℝ (fun t : Inputs q μ ↦ t.2.2) p :=
    ((ContinuousLinearMap.snd ℝ _ _).analyticAt p.2).comp
      ((ContinuousLinearMap.snd ℝ _ _).analyticAt p)
  have hu := ((integrateCLM (A := EndpointAlg q) μ).analyticAt_bilinear
    ((reference q R Y).kernel (distance p.1 p.2.1), p.2.2)).restrictScalars (𝕜 := ℝ)
  exact hu.comp (f := fun t : Inputs q μ ↦
    ((reference q R Y).kernel (distance t.1 t.2.1), t.2.2)) (x := p) (hk.prod ht)

theorem eventually_layer_eval (q : ℕ) [NeZero q] (h : ‖Y‖ < R) (ρ : Lp ℂ 2 μ) :
    ∀ᶠ p : Inputs q μ in 𝓝 (mode q 1 R, Y, ρ), ∀ θ : ℝ,
      eval q θ (layer q μ R Y p) = layerField μ p.2.1 p.2.2 physicalH0 (eval q θ p.1) := by
  have ht : Tendsto (fun p : Inputs q μ ↦ distance p.1 p.2.1)
      (𝓝 (mode q 1 R, Y, ρ)) (𝓝 (reference q R Y).D) :=
    (input_analytic q (mode q 1 R, Y, ρ)).continuousAt.tendsto
  filter_upwards [ht.eventually (reference q R Y).eventually_close] with p hp θ
  rw [layer, ← EndpointAlg.evalCLM_apply, integrate_eval]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  exact congrArg (fun u ↦ p.2.2 t * u) (kernel_distance_eval q h hp θ t).2

end Actual

end FPW.RemoteLayer
