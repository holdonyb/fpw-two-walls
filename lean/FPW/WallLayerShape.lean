import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import FPW.WallLayerKernel
import FPW.WallDivide
import Mathlib.Topology.ContinuousMap.Bounded.Star
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Removing the logarithmic diagonal from the moving wall layer

Three bounded continuous functions carry the kernel and its two partial
derivatives. Their product norm controls the whole C¹ norm. The one
fixed factor containing a logarithm vanishes to second order up to the
logarithm on the diagonal. All dependence on the shape passes through
the extended divided difference.
-/

noncomputable section
namespace FPW.WallLayerShape
open Filter Set Complex FormalMultilinearSeries BoundedContinuousFunction
open WallLayerKernel WallDivide
open scoped Real Topology ENNReal NNReal Nat

/-! ## Scalar calculus lifted to the Banach algebra of two-angle functions -/

variable {c : ℕ → ℂ} {f : ℂ → ℂ} {R : ℝ≥0∞} {a : ℂ}

theorem lift_radius (c : ℕ → ℂ) : (ofScalars ℂ c).radius ≤ (ofScalars B c).radius :=
  radius_le_of_le fun n => by rw [ofScalars_norm, ofScalars_norm]

theorem lift_analytic (hf : HasFPowerSeriesOnBall f (ofScalars ℂ c) a R)
    {w : B} (hw : w ∈ Metric.eball (0 : B) R) :
    AnalyticAt ℂ (ofScalarsSum c) w :=
  FormalMultilinearSeries.analyticOnNhd (p := ofScalars B c) w
    ((Metric.eball_subset_eball (hf.r_le.trans (lift_radius c))) hw)

theorem lift_apply (hf : HasFPowerSeriesOnBall f (ofScalars ℂ c) a R)
    {w : B} (hw : w ∈ Metric.eball (0 : B) R) (x : XY) :
    ofScalarsSum c w x = f (a + w x) := by
  have hx : w x ∈ Metric.eball (0 : ℂ) R := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm] at hw ⊢
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (w.norm_coe_le_norm x)) hw
  have hl := (ofScalars B c).hasSum
    ((Metric.eball_subset_eball (hf.r_le.trans (lift_radius c))) hw)
  have he := (evalCLM ℂ x : B →L[ℂ] ℂ).hasSum hl
  apply he.unique
  refine (hf.hasSum hx).congr_fun fun n => ?_
  simp only [ofScalars_apply_eq, evalCLM_apply, BoundedContinuousFunction.smul_apply,
    BoundedContinuousFunction.pow_apply]

def taylorCoeff (f : ℂ → ℂ) (a : ℂ) (n : ℕ) := iteratedDeriv n f a / (n.factorial : ℂ)

def liftLocal (f : ℂ → ℂ) (a : ℂ) (w : B) : B :=
  ofScalarsSum (taylorCoeff f a) (w - const XY a)

theorem liftLocal_analytic (hf : AnalyticAt ℂ f a) :
    AnalyticAt ℂ (liftLocal f a) (const XY a) := by
  obtain ⟨r, hr⟩ : HasFPowerSeriesAt f (ofScalars ℂ (taylorCoeff f a)) a :=
    hf.hasFPowerSeriesAt
  have hs : const XY a - const XY a ∈ Metric.eball (0 : B) r := by
    rw [sub_self]
    exact Metric.mem_eball_self hr.r_pos
  exact (lift_analytic hr hs).comp (f := fun w : B => w - const XY a)
    (analyticAt_id.sub analyticAt_const)

theorem liftLocal_eventually (hf : AnalyticAt ℂ f a) :
    ∀ᶠ w : B in 𝓝 (const XY a), ∀ x, liftLocal f a w x = f (w x) := by
  obtain ⟨r, hr⟩ : HasFPowerSeriesAt f (ofScalars ℂ (taylorCoeff f a)) a :=
    hf.hasFPowerSeriesAt
  have ht : Tendsto (fun w : B => w - const XY a) (𝓝 (const XY a)) (𝓝 0) := by
    have ht' : Tendsto (fun w : B => w) (𝓝 (const XY a)) (𝓝 (const XY a)) := tendsto_id
    simpa using ht'.sub_const (const XY a)
  filter_upwards [ht.eventually (Metric.eball_mem_nhds 0 hr.r_pos)] with w hw
  intro x
  unfold liftLocal
  rw [lift_apply hr hw, BoundedContinuousFunction.sub_apply, BoundedContinuousFunction.const_apply,
    add_sub_cancel]

theorem entire_analytic (hf : HasFPowerSeriesOnBall f (ofScalars ℂ c) 0 ⊤) (w : B) :
    AnalyticAt ℂ (ofScalarsSum c) w := lift_analytic hf (by simp)

theorem entire_apply (hf : HasFPowerSeriesOnBall f (ofScalars ℂ c) 0 ⊤)
    (w : B) (x : XY) : ofScalarsSum c w x = f (w x) := by
  simpa only [zero_add] using lift_apply hf (w := w) (by simp) x

/-! ## The fixed real-variable logarithm -/

def weight (x : ℝ) : ℝ := x * (x * Real.log x)
def weightD (x : ℝ) : ℝ := 2 * (x * Real.log x) + x

theorem weight_continuous : Continuous weight := continuous_id.mul Real.continuous_mul_log

theorem weightD_continuous : Continuous weightD :=
  (continuous_const.mul Real.continuous_mul_log).add continuous_id

theorem weight_deriv (x : ℝ) : HasDerivAt weight (weightD x) x := by
  by_cases hx : x = 0
  · subst x
    rw [hasDerivAt_iff_tendsto_slope]
    have h := (Real.continuous_mul_log.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
    simp only [zero_mul] at h
    rw [show weightD 0 = 0 by simp [weightD]]
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hne : y ≠ 0 := hy
    rw [slope_def_field]
    simp only [weight, zero_mul, sub_zero]
    field_simp
  · convert! (hasDerivAt_id' x).mul (Real.hasDerivAt_mul_log hx) using 1
    unfold weightD
    ring

def signedChord (t : ℝ) := 2 * Real.sin (t / 2)
def signedD (t : ℝ) := Real.cos (t / 2)

theorem signedChord_deriv (t : ℝ) : HasDerivAt signedChord (signedD t) t := by
  convert! (((hasDerivAt_id' t).div_const 2).sin).const_mul 2 using 1
  unfold signedD
  ring

theorem chord_norm (t v : ℝ) :
    ‖wallPhase t - wallPhase v‖ = |signedChord (t - v)| := by
  have he : ((Complex.exp (I * ((t - v : ℝ) : ℂ)) - 1) * wallPhase v) =
      wallPhase t - wallPhase v := by
    rw [sub_mul, one_mul, wallPhase, ← Complex.exp_add, wallPhase, ofReal_sub]
    congr 2
    ring
  rw [← he, norm_mul, show ‖wallPhase v‖ = 1 from Complex.norm_exp_ofReal_mul_I v,
    mul_one, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
  rfl

def trigPair (x : XY) : ℝ × ℝ := (signedChord (x.1 - x.2), signedD (x.1 - x.2))

private theorem trigPair_mem (x : XY) : trigPair x ∈ Metric.closedBall (0 : ℝ × ℝ) 2 := by
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, trigPair]
  simp only [signedChord, signedD, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact max_le (mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 2) (Real.abs_sin_le_one _))
    ((Real.abs_cos_le_one _).trans (by norm_num))

def trigLift (f : ℝ × ℝ → ℝ) (hf : Continuous f) : B :=
  let h := (isCompact_closedBall (0 : ℝ × ℝ) 2).exists_bound_of_continuousOn hf.continuousOn
  let g : C(XY, ℂ) := ⟨fun x => (f (trigPair x) : ℂ), by
    have ht : Continuous trigPair := by unfold trigPair signedChord signedD; fun_prop
    exact Complex.continuous_ofReal.comp (hf.comp ht)⟩
  mkOfBound g (h.choose + h.choose) (by
    intro x y
    have he (z : XY) : ‖g z‖ ≤ h.choose := by
      change ‖(f (trigPair z) : ℂ)‖ ≤ _
      rw [Complex.norm_real]
      exact h.choose_spec _ (trigPair_mem z)
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (add_le_add (he x) (he y)))

def chordSq : B := trigLift (fun y => y.1 ^ 2) (by fun_prop)
def chordSqD : B := trigLift (fun y => 2 * y.1 * y.2) (by fun_prop)
def chordLog : B := trigLift (fun y => weight y.1) (weight_continuous.comp continuous_fst)
def chordLogD : B := trigLift (fun y => weightD y.1 * y.2)
  ((weightD_continuous.comp continuous_fst).mul continuous_snd)

theorem chordSq_apply (t v : ℝ) :
    chordSq (t,v) = (‖wallPhase t - wallPhase v‖ : ℂ) ^ 2 := by
  change ((signedChord (t - v) ^ 2 : ℝ) : ℂ) = _
  rw [chord_norm, ← ofReal_pow, sq_abs]

theorem chordLog_apply (t v : ℝ) :
    chordLog (t,v) = chordSq (t,v) * (Real.log ‖wallPhase t - wallPhase v‖ : ℂ) := by
  change ((weight (signedChord (t - v))) : ℂ) = _
  rw [chordSq_apply, chord_norm, Real.log_abs, ← ofReal_pow, sq_abs, weight]
  push_cast
  ring

theorem chordSq_fst (t v : ℝ) :
    HasDerivAt (fun y => chordSq (y,v)) (chordSqD (t,v)) t := by
  have h := (signedChord_deriv (t - v)).comp t ((hasDerivAt_id' t).sub_const v)
  change HasDerivAt (fun y : ℝ => ((signedChord (y-v) ^ 2 : ℝ) : ℂ))
    ((2 * signedChord (t-v) * signedD (t-v) : ℝ) : ℂ) t
  simpa [Pi.pow_def, Function.comp_def] using (h.pow 2).ofReal_comp

theorem chordSq_snd (t v : ℝ) :
    HasDerivAt (fun y => chordSq (t,y)) (-chordSqD (t,v)) v := by
  have h := (signedChord_deriv (t - v)).comp v ((hasDerivAt_id' v).const_sub t)
  change HasDerivAt (fun y : ℝ => ((signedChord (t-y) ^ 2 : ℝ) : ℂ))
    (-((2 * signedChord (t-v) * signedD (t-v) : ℝ) : ℂ)) v
  simpa [Pi.pow_def, Function.comp_def] using (h.pow 2).ofReal_comp

theorem chordLog_fst (t v : ℝ) :
    HasDerivAt (fun y => chordLog (y,v)) (chordLogD (t,v)) t := by
  have h := (signedChord_deriv (t - v)).comp t ((hasDerivAt_id' t).sub_const v)
  change HasDerivAt (fun y : ℝ => (weight (signedChord (y-v)) : ℂ))
    ((weightD (signedChord (t-v)) * signedD (t-v) : ℝ) : ℂ) t
  simpa [Function.comp_def] using ((weight_deriv _).comp t h).ofReal_comp

theorem chordLog_snd (t v : ℝ) :
    HasDerivAt (fun y => chordLog (t,y)) (-chordLogD (t,v)) v := by
  have h := (signedChord_deriv (t - v)).comp v ((hasDerivAt_id' v).const_sub t)
  change HasDerivAt (fun y : ℝ => (weight (signedChord (t-y)) : ℂ))
    (-((weightD (signedChord (t-v)) * signedD (t-v) : ℝ) : ℂ)) v
  simpa [Function.comp_def] using ((weight_deriv _).comp v h).ofReal_comp

/-! ## Analytic families with both real angular derivatives -/

abbrev Shape := ModeBanach.Space

structure Jet where
  val : Shape → B
  fst : Shape → B
  snd : Shape → B
  analytic : AnalyticAt ℝ val 0
  analytic₁ : AnalyticAt ℝ fst 0
  analytic₂ : AnalyticAt ℝ snd 0
  deriv₁ : ∀ᶠ u in 𝓝 (0 : Shape), ∀ t v : ℝ,
    HasDerivAt (fun y => val u (y,v)) (fst u (t,v)) t
  deriv₂ : ∀ᶠ u in 𝓝 (0 : Shape), ∀ t v : ℝ,
    HasDerivAt (fun y => val u (t,y)) (snd u (t,v)) v

namespace Jet

def fixed (z : ℂ) : Jet where
  val _ := const XY z
  fst _ := 0
  snd _ := 0
  analytic := analyticAt_const
  analytic₁ := analyticAt_const
  analytic₂ := analyticAt_const
  deriv₁ := Eventually.of_forall fun _ t _ => hasDerivAt_const t z
  deriv₂ := Eventually.of_forall fun _ _ v => hasDerivAt_const v z

def plus (p q : Jet) : Jet where
  val u := p.val u + q.val u
  fst u := p.fst u + q.fst u
  snd u := p.snd u + q.snd u
  analytic := p.analytic.add q.analytic
  analytic₁ := p.analytic₁.add q.analytic₁
  analytic₂ := p.analytic₂.add q.analytic₂
  deriv₁ := by
    filter_upwards [p.deriv₁, q.deriv₁] with u hp hq t v
    exact (hp t v).add (hq t v)
  deriv₂ := by
    filter_upwards [p.deriv₂, q.deriv₂] with u hp hq t v
    exact (hp t v).add (hq t v)

def times (p q : Jet) : Jet where
  val u := p.val u * q.val u
  fst u := p.fst u * q.val u + p.val u * q.fst u
  snd u := p.snd u * q.val u + p.val u * q.snd u
  analytic := p.analytic.mul q.analytic
  analytic₁ := (p.analytic₁.mul q.analytic).add (p.analytic.mul q.analytic₁)
  analytic₂ := (p.analytic₂.mul q.analytic).add (p.analytic.mul q.analytic₂)
  deriv₁ := by
    filter_upwards [p.deriv₁, q.deriv₁] with u hp hq t v
    exact (hp t v).mul (hq t v)
  deriv₂ := by
    filter_upwards [p.deriv₂, q.deriv₂] with u hp hq t v
    exact (hp t v).mul (hq t v)

def reflect (p : Jet) : Jet where
  val u := star (p.val u)
  fst u := star (p.fst u)
  snd u := star (p.snd u)
  analytic := ((starL' ℝ (A := B)).toContinuousLinearMap.analyticAt _).comp p.analytic
  analytic₁ := ((starL' ℝ (A := B)).toContinuousLinearMap.analyticAt _).comp p.analytic₁
  analytic₂ := ((starL' ℝ (A := B)).toContinuousLinearMap.analyticAt _).comp p.analytic₂
  deriv₁ := by
    filter_upwards [p.deriv₁] with u hp t v
    exact (starL' ℝ (A := ℂ)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hp t v)
  deriv₂ := by
    filter_upwards [p.deriv₂] with u hp t v
    exact (starL' ℝ (A := ℂ)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt v (hp t v)

def compose (p : Jet) (F F' : B → B) (g : ℂ → ℂ)
    (hF : AnalyticAt ℂ F (p.val 0)) (hF' : AnalyticAt ℂ F' (p.val 0))
    (hd : ∀ᶠ u in 𝓝 (0 : Shape), ∀ x : XY,
      F (p.val u) x = g (p.val u x) ∧ HasDerivAt g (F' (p.val u) x) (p.val u x)) : Jet where
  val u := F (p.val u)
  fst u := F' (p.val u) * p.fst u
  snd u := F' (p.val u) * p.snd u
  analytic := (hF.restrictScalars (𝕜 := ℝ)).comp p.analytic
  analytic₁ := ((hF'.restrictScalars (𝕜 := ℝ)).comp p.analytic).mul p.analytic₁
  analytic₂ := ((hF'.restrictScalars (𝕜 := ℝ)).comp p.analytic).mul p.analytic₂
  deriv₁ := by
    filter_upwards [p.deriv₁, hd] with u hp hg t v
    simp only [(hg _).1, BoundedContinuousFunction.mul_apply]
    exact (hg (t,v)).2.comp t (hp t v)
  deriv₂ := by
    filter_upwards [p.deriv₂, hd] with u hp hg t v
    simp only [(hg _).1, BoundedContinuousFunction.mul_apply]
    exact (hg (t,v)).2.comp v (hp t v)

def entire (p : Jet) (hf : HasFPowerSeriesOnBall f (ofScalars ℂ c) 0 ⊤) : Jet :=
  p.compose (ofScalarsSum c) (ofScalarsSum (dCoeff c)) f (entire_analytic hf _)
    (entire_analytic (series_deriv hf) _) (Eventually.of_forall fun u x => by
      refine ⟨entire_apply hf _ _, ?_⟩
      rw [entire_apply (series_deriv hf)]
      exact (hf.analyticAt_of_mem (by simp)).differentiableAt.hasDerivAt)

theorem entire_eval (p : Jet) (hf : HasFPowerSeriesOnBall f (ofScalars ℂ c) 0 ⊤)
    (u : Shape) (x : XY) : (p.entire hf).val u x = f (p.val u x) :=
  entire_apply hf _ _

end Jet

/-! ## Geometry and the regular logarithm of the divided difference -/

def qJet : Jet where
  val _ := chordSq
  fst _ := chordSqD
  snd _ := -chordSqD
  analytic := analyticAt_const
  analytic₁ := analyticAt_const
  analytic₂ := analyticAt_const
  deriv₁ := Eventually.of_forall fun _ => chordSq_fst
  deriv₂ := Eventually.of_forall fun _ => chordSq_snd

def kJet : Jet where
  val _ := chordLog
  fst _ := chordLogD
  snd _ := -chordLogD
  analytic := analyticAt_const
  analytic₁ := analyticAt_const
  analytic₂ := analyticAt_const
  deriv₁ := Eventually.of_forall fun _ => chordLog_fst
  deriv₂ := Eventually.of_forall fun _ => chordLog_snd

variable {L : ℝ} {s : ℕ}

def dJet (a : ℝ) (hL : 0 ≤ L) (hs : 4 ≤ s) : Jet where
  val := D a hL hs
  fst := correction₁ a hL hs
  snd := correction₂ a hL hs
  analytic := analyticAt_const.add ((correction a hL hs).analyticAt _)
  analytic₁ := (correction₁ a hL hs).analyticAt _
  analytic₂ := (correction₂ a hL hs).analyticAt _
  deriv₁ := Eventually.of_forall (D_hasDerivAt_fst a hL hs)
  deriv₂ := Eventually.of_forall (D_hasDerivAt_snd a hL hs)

def sJet (a : ℝ) (hL : 0 ≤ L) (hs : 4 ≤ s) : Jet :=
  (dJet a hL hs).times (dJet a hL hs).reflect

theorem sJet_apply (a : ℝ) (hL : 0 ≤ L) (hs : 4 ≤ s) (u : Shape) (x : XY) :
    (sJet a hL hs).val u x = ((‖D a hL hs u x‖ ^ 2 : ℝ) : ℂ) := by
  change D a hL hs u x * star (D a hL hs u x) = _
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem sJet_zero (a : ℝ) (hL : 0 ≤ L) (hs : 4 ≤ s) :
    (sJet a hL hs).val 0 = const XY (((a ^ 2 : ℝ) : ℂ)) := by
  ext x
  rw [sJet_apply, D_apply, map_zero]
  simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem sJet_slit {a : ℝ} (ha : 0 < a) (hL : 0 ≤ L) (hs : 4 ≤ s) :
    ∀ᶠ u in 𝓝 (0 : Shape), ∀ x : XY, (sJet a hL hs).val u x ∈ Complex.slitPlane := by
  filter_upwards [WarpCylinder.eventually_small hL s] with u hu x
  rw [sJet_apply, Complex.ofReal_mem_slitPlane]
  exact pow_pos (norm_pos_iff.mpr (D_ne_zero ha hL hs hu x.1 x.2)) _

def logJet {a : ℝ} (ha : 0 < a) (hL : 0 ≤ L) (hs : 4 ≤ s) : Jet :=
  let z : ℂ := ((a ^ 2 : ℝ) : ℂ)
  have hl : AnalyticAt ℂ Complex.log z :=
    analyticAt_clog (Complex.ofReal_mem_slitPlane.mpr (pow_pos ha 2))
  (sJet a hL hs).compose (liftLocal Complex.log z) (liftLocal (deriv Complex.log) z)
    Complex.log
    (by rw [sJet_zero]; exact liftLocal_analytic hl)
    (by rw [sJet_zero]; exact liftLocal_analytic hl.deriv)
    (by
      have ht := (sJet a hL hs).analytic.continuousAt.tendsto
      rw [sJet_zero] at ht
      filter_upwards [ht.eventually (liftLocal_eventually hl),
        ht.eventually (liftLocal_eventually hl.deriv), sJet_slit ha hL hs] with u hu hd hm x
      refine ⟨hu x, ?_⟩
      rw [hd x]
      exact (analyticAt_clog (hm x)).differentiableAt.hasDerivAt)

theorem logJet_eventually {a : ℝ} (ha : 0 < a) (hL : 0 ≤ L) (hs : 4 ≤ s) :
    ∀ᶠ u in 𝓝 (0 : Shape), ∀ x : XY, (logJet ha hL hs).val u x =
      (2 : ℂ) * (Real.log ‖D a hL hs u x‖ : ℂ) := by
  have hl : AnalyticAt ℂ Complex.log ((a ^ 2 : ℝ) : ℂ) :=
    analyticAt_clog (Complex.ofReal_mem_slitPlane.mpr (pow_pos ha 2))
  have ht := (sJet a hL hs).analytic.continuousAt.tendsto
  rw [sJet_zero] at ht
  filter_upwards [ht.eventually (liftLocal_eventually hl)] with u hu x
  change liftLocal Complex.log ((a ^ 2 : ℝ) : ℂ) ((sJet a hL hs).val u) x = _
  rw [hu x, sJet_apply, ← Complex.ofReal_log (sq_nonneg _), Real.log_pow]
  push_cast
  rfl

/-! ## The moving wall kernel and its two derivatives -/

theorem Jtail_series : HasFPowerSeriesOnBall Jtail (ofScalars ℂ tailCoeff) 0 ⊤ :=
  tailCoeff_majorized.series

/-- S = |D|², Q is the fixed squared chord, and Q log|chord| is C¹.
Subtracting the unscaled angular logarithm leaves three regular terms. -/
def wallJetPos {a : ℝ} (ha : 0 < a) (hL : 0 ≤ L) (hs : 4 ≤ s) : Jet :=
  let S := sJet a hL hs
  let R := S.times qJet
  let F := R.entire E_series
  let G := (R.entire J_series).times ((Jet.fixed (1 / 2)).times (logJet ha hL hs))
  let H := (R.entire Jtail_series).times (S.times kJet)
  (Jet.fixed hankelLogFactor).times ((F.plus G).plus H)

/-- Zero extension outside the physical interval a > 0. -/
def wallJet (a : ℝ) (hL : 0 ≤ L) (hs : 4 ≤ s) : Jet :=
  if ha : 0 < a then wallJetPos ha hL hs else Jet.fixed 0

def kernel (a : ℝ) (hL : 0 ≤ L) (hs : 4 ≤ s) := (wallJet a hL hs).val
def kernel₁ (a : ℝ) (hL : 0 ≤ L) (hs : 4 ≤ s) := (wallJet a hL hs).fst
def kernel₂ (a : ℝ) (hL : 0 ≤ L) (hs : 4 ≤ s) := (wallJet a hL hs).snd

theorem kernel_analytic {a : ℝ} (_ha : 0 < a) (hL : 0 ≤ L) (hs : 4 ≤ s) :
    AnalyticAt ℝ (kernel a hL hs) 0 := (wallJet a hL hs).analytic

theorem kernel₁_analytic {a : ℝ} (_ha : 0 < a) (hL : 0 ≤ L) (hs : 4 ≤ s) :
    AnalyticAt ℝ (kernel₁ a hL hs) 0 := (wallJet a hL hs).analytic₁

theorem kernel₂_analytic {a : ℝ} (_ha : 0 < a) (hL : 0 ≤ L) (hs : 4 ≤ s) :
    AnalyticAt ℝ (kernel₂ a hL hs) 0 := (wallJet a hL hs).analytic₂

theorem kernel_hasDerivAt_fst {a : ℝ} (_ha : 0 < a) (hL : 0 ≤ L) (hs : 4 ≤ s) :
    ∀ᶠ u in 𝓝 (0 : Shape), ∀ t v : ℝ, HasDerivAt
      (fun y => kernel a hL hs u (y,v)) (kernel₁ a hL hs u (t,v)) t :=
  (wallJet a hL hs).deriv₁

theorem kernel_hasDerivAt_snd {a : ℝ} (_ha : 0 < a) (hL : 0 ≤ L) (hs : 4 ≤ s) :
    ∀ᶠ u in 𝓝 (0 : Shape), ∀ t v : ℝ, HasDerivAt
      (fun y => kernel a hL hs u (t,y)) (kernel₂ a hL hs u (t,v)) v :=
  (wallJet a hL hs).deriv₂

theorem jet_value {a : ℝ} (ha : 0 < a) (hL : 0 ≤ L) (hs : 4 ≤ s)
    (u : Shape) (x : XY) :
    kernel a hL hs u x =
      let S := (sJet a hL hs).val u x
      let R := S * chordSq x
      hankelLogFactor * (E R + J R * (1 / 2 * (logJet ha hL hs).val u x) +
        Jtail R * (S * chordLog x)) := by
  rw [kernel, wallJet, dif_pos ha]
  let S := sJet a hL hs
  let R := S.times qJet
  change hankelLogFactor *
    ((R.entire E_series).val u x +
     (R.entire J_series).val u x * (1 / 2 * (logJet ha hL hs).val u x) +
     (R.entire Jtail_series).val u x * (S.val u x * chordLog x)) = _
  rw [Jet.entire_eval, Jet.entire_eval, Jet.entire_eval]
  rfl

/-- Off-diagonal representation with no principal-value convention. -/
theorem kernel_eq {a : ℝ} (ha : 0 < a) (hL : 0 ≤ L) (hs : 4 ≤ s) :
    ∀ᶠ u in 𝓝 (0 : Shape), ∀ t v : ℝ, wallPhase t ≠ wallPhase v →
      kernel a hL hs u (t,v) =
        physicalH0 ‖recoveredWall a (ModeBanach.ev L 0 s) u t -
          recoveredWall a (ModeBanach.ev L 0 s) u v‖ -
        hankelLogFactor * (Real.log ‖wallPhase t - wallPhase v‖ : ℂ) := by
  filter_upwards [logJet_eventually ha hL hs, WarpCylinder.eventually_small hL s] with u hu hsm t v hne
  have hd := norm_pos_iff.mpr (D_ne_zero ha hL hs hsm t v)
  have hq := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [jet_value ha, ← D_wall_mul_sub a hL hs, norm_mul, physical_split (mul_pos hd hq), Real.log_mul hd.ne' hq.ne']
  dsimp only
  rw [hu, sJet_apply, chordLog_apply, chordSq_apply, ofReal_pow, ofReal_mul,
    mul_pow, ofReal_add]
  rw [J_eq]
  ring

theorem kernel_eq_of_phase {a : ℝ} (ha : 0 < a) (hL : 0 ≤ L) (hs : 4 ≤ s) :
    ∀ᶠ u in 𝓝 (0 : Shape), ∀ t v t' v' : ℝ, wallPhase t = wallPhase t' →
      wallPhase v = wallPhase v' → kernel a hL hs u (t,v) = kernel a hL hs u (t',v') := by
  filter_upwards [logJet_eventually ha hL hs] with u hu t v t' v' ht hv
  have hd := D_eq_of_phase a hL hs u (x := (t,v)) (y := (t',v')) ht hv
  rw [jet_value ha, jet_value ha]
  dsimp only
  simp only [hu, sJet_apply, chordLog_apply, chordSq_apply, hd, ht, hv]

theorem kernel_periodic_fst {a : ℝ} (ha : 0 < a) (hL : 0 ≤ L) (hs : 4 ≤ s) :
    ∀ᶠ u in 𝓝 (0 : Shape), ∀ v : ℝ,
      Function.Periodic (fun t => kernel a hL hs u (t,v)) (2 * π) := by
  filter_upwards [kernel_eq_of_phase ha hL hs] with u hu v t
  exact hu _ _ _ _ (by rw [wallPhase, ofReal_add, ofReal_mul, ofReal_ofNat, add_mul,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]; rfl) rfl

theorem kernel_periodic_snd {a : ℝ} (ha : 0 < a) (hL : 0 ≤ L) (hs : 4 ≤ s) :
    ∀ᶠ u in 𝓝 (0 : Shape), ∀ t : ℝ,
      Function.Periodic (fun v => kernel a hL hs u (t,v)) (2 * π) := by
  filter_upwards [kernel_eq_of_phase ha hL hs] with u hu t v
  exact hu _ _ _ _ rfl (by rw [wallPhase, ofReal_add, ofReal_mul, ofReal_ofNat, add_mul,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]; rfl)


end FPW.WallLayerShape
