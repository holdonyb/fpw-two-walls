import FPW.RemoteVelocity
import FPW.RemoteSlope
import FPW.WallObservation
import FPW.WallOrbit

/-!
# End data of the physical pair of central layers

The source positions and the splitting of the density are exactly those
used to define WallObservation.field. The target and the derivative
direction use the same shape with one fewer order for the derivative.
-/

noncomputable section
namespace FPW.RemoteWall
open Set Filter Topology ModeBanach WallVariation EndpointAlg BoundedContinuousFunction
open scoped Real

local instance : Fact (0 < (2 : ℝ) * π) := ⟨by positivity⟩

abbrev Params := Space × LogCircleL2

def radius : ℝ := a * Real.exp (2*gap)

theorem radius_gt : a < radius := by
  have h := gap_pos
  exact lt_mul_of_one_lt_right WallObservation.a_pos
    (Real.one_lt_exp_iff.mpr (by positivity))

theorem end_mem : 2*gap ∈ Icc 0 (2*gap) := IncidentWallBasis.end_mem gap_pos.le

section Source
variable {s : ℕ}

def source (s : ℕ) (fixed : Bool) (g : Space) : LogTheta →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfCompact (WallObservation.source s g fixed)

theorem source_moving (s : ℕ) (g : Space) (u : LogTheta) :
    source s false g u = moving a 0 s g u := rfl

theorem source_fixed (s : ℕ) (g : Space) (u : LogTheta) :
    source s true g u = diskSource 0 (a/2) u := rfl

theorem source_inside (hs : 4 ≤ s) (fixed : Bool) : ‖source s fixed 0‖ < radius := by
  refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le WallObservation.a_pos.le).mpr ?_)
    radius_gt
  intro u
  cases fixed
  · rw [source_moving, WallObservation.moving_zero a WallObservation.inner_mem hs,
      WallObservation.disk_norm WallObservation.a_pos]
  · rw [source_fixed, WallObservation.disk_norm (half_pos WallObservation.a_pos)]
    exact half_le_self WallObservation.a_pos.le

private def variation (hs : 4 ≤ s) : Space →L[ℝ] LogTheta →ᵇ ℂ := by
  let L : Space →ₗ[ℝ] LogTheta →ᵇ ℂ :=
    { toFun := fun g ↦ source s false g - source s false 0
      map_add' := by
        intro g h
        apply BoundedContinuousFunction.ext
        intro u
        induction u using QuotientAddGroup.induction_on with
        | _ t =>
          simp only [BoundedContinuousFunction.sub_apply, BoundedContinuousFunction.add_apply,
            source_moving, moving_real a WallObservation.inner_mem hs, recoveredWall, map_add,
            map_zero]
          ring
      map_smul' := by
        intro c g
        apply BoundedContinuousFunction.ext
        intro u
        induction u using QuotientAddGroup.induction_on with
        | _ t =>
          simp only [RingHom.id_apply, BoundedContinuousFunction.sub_apply,
            BoundedContinuousFunction.smul_apply, source_moving, moving_real a WallObservation.inner_mem hs,
            recoveredWall, map_smul, Complex.real_smul, map_zero]
          ring }
  refine L.mkContinuous (|a| * traceBound s) (fun g ↦ ?_)
  have ha := WallObservation.curve_bound a WallObservation.inner_mem hs g 0
  rw [sub_zero] at ha
  apply (BoundedContinuousFunction.norm_le ((norm_nonneg _).trans ha)).mpr
  intro t
  exact ((WallObservation.curve a 0 s g - WallObservation.curve a 0 s 0).norm_coe_le_norm t).trans ha

theorem source_analytic (hs : 4 ≤ s) (fixed : Bool) (g : Space) :
    AnalyticAt ℝ (source s fixed) g := by
  cases fixed
  · have h : source s false = fun u ↦ variation hs u + source s false 0 := by
      funext u
      exact (sub_add_cancel _ _).symm
    rw [h]
    exact ((variation hs).analyticAt _).fun_add analyticAt_const
  · exact analyticAt_const (𝕜 := ℝ) (v := source s true 0) (x := g)

def split (fixed : Bool) : LogCircleL2 →L[ℂ] LogCircleL2 :=
  if fixed then WallDiagonal.inner else WallDiagonal.outer

def component (s : ℕ) (fixed : Bool) (p : Params) : Field :=
  layerField logCircleMeasure (source s fixed p.1) (split fixed p.2) physicalH0

theorem field_eq (hs : 4 ≤ s) (p : Params) :
    WallObservation.field hs p.1 p.2 = component s false p + component s true p := by
  rw [WallObservation.field, WallObservation.y_eq hs]
  rfl

end Source

section GeneralTrace
variable {s n : ℕ} [NeZero n]

abbrev Input (n : ℕ) := RemoteLayer.Inputs n logCircleMeasure

def payload (s : ℕ) (fixed : Bool) (X : Space → EndpointAlg n) (p : Params) : Input n :=
  (X p.1, source s fixed p.1, split fixed p.2)

def tracePart (s : ℕ) (fixed : Bool) (X : Space → EndpointAlg n) (p : Params) :=
  RemoteLayer.layer n logCircleMeasure radius (source s fixed 0) (payload s fixed X p)

def slopePart (s : ℕ) (fixed : Bool) (X V : Space → EndpointAlg n) (p : Params) :=
  RemoteLayer.slope n logCircleMeasure radius (source s fixed 0) (payload s fixed X p) (V p.1)

variable {X V : Space → EndpointAlg n}

omit [NeZero n] in
theorem payload_analytic (hs : 4 ≤ s) (fixed : Bool) (f : LogCircleL2)
    (hX : AnalyticAt ℝ X 0) : AnalyticAt ℝ (payload s fixed X) (0,f) := by
  have h₁ := (ContinuousLinearMap.fst ℝ Space LogCircleL2).analyticAt (0,f)
  have h₂ := (ContinuousLinearMap.snd ℝ Space LogCircleL2).analyticAt (0,f)
  exact (hX.comp (f := fun p : Params ↦ p.1) (x := (0,f)) h₁).prod
    (((source_analytic hs fixed 0).comp (f := fun p : Params ↦ p.1) (x := (0,f)) h₁).prod
      ((((split fixed).restrictScalars ℝ).analyticAt f).comp
        (f := fun p : Params ↦ p.2) (x := (0,f)) h₂))

theorem payload_zero (s : ℕ) (fixed : Bool) (f : LogCircleL2)
    (h₀ : X 0 = mode n 1 radius) : payload s fixed X (0,f) =
      (mode n 1 radius, source s fixed 0, split fixed f) := by
  simp only [payload, h₀]

theorem tracePart_analytic (hs : 4 ≤ s) (fixed : Bool) (f : LogCircleL2)
    (hX : AnalyticAt ℝ X 0) (h₀ : X 0 = mode n 1 radius) :
    AnalyticAt ℝ (tracePart s fixed X) (0,f) := by
  have h := RemoteLayer.layer_analytic n (source_inside hs fixed) (split fixed f)
  rw [← payload_zero s fixed f h₀] at h
  exact h.comp (payload_analytic hs fixed f hX)

theorem slopePart_analytic (hs : 4 ≤ s) (fixed : Bool) (f : LogCircleL2)
    (hX : AnalyticAt ℝ X 0) (h₀ : X 0 = mode n 1 radius) (hV : AnalyticAt ℝ V 0) :
    AnalyticAt ℝ (slopePart s fixed X V) (0,f) := by
  have h := RemoteLayer.slope_analytic n (source_inside hs fixed) (split fixed f) (V 0)
  rw [← payload_zero s fixed f h₀] at h
  have hi := (payload_analytic hs fixed f hX).prod (hV.comp
    (f := fun p : Params ↦ p.1) (x := (0,f))
    ((ContinuousLinearMap.fst ℝ Space LogCircleL2).analyticAt (0,f)))
  exact h.comp (f := fun p : Params ↦ (payload s fixed X p, V p.1)) (x := (0,f)) hi

theorem eventually_tracePart (hs : 4 ≤ s) (fixed : Bool) (f : LogCircleL2)
    (hX : AnalyticAt ℝ X 0) (h₀ : X 0 = mode n 1 radius) :
    ∀ᶠ p : Params in 𝓝 (0,f), ∀ θ : ℝ, eval n θ (tracePart s fixed X p) =
      component s fixed p (eval n θ (X p.1)) := by
  have h := RemoteLayer.eventually_layer_eval n (source_inside hs fixed) (split fixed f)
  rw [← payload_zero s fixed f h₀] at h
  exact (payload_analytic hs fixed f hX).continuousAt.tendsto.eventually h

theorem eventually_slopePart (hs : 4 ≤ s) (fixed : Bool) (f : LogCircleL2)
    (hX : AnalyticAt ℝ X 0) (h₀ : X 0 = mode n 1 radius) (V : Space → EndpointAlg n) :
    ∀ᶠ p : Params in 𝓝 (0,f), ∀ θ : ℝ, AnalyticAt ℝ (component s fixed p) (eval n θ (X p.1)) ∧
      eval n θ (slopePart s fixed X V p) =
        fderiv ℝ (component s fixed p) (eval n θ (X p.1)) (eval n θ (V p.1)) := by
  have h := RemoteLayer.eventually_slope_data n (source_inside hs fixed) (split fixed f)
  rw [← payload_zero s fixed f h₀] at h
  filter_upwards [(payload_analytic hs fixed f hX).continuousAt.tendsto.eventually h] with p hp θ
  exact ⟨(hp θ).1, (hp θ).2 (V p.1)⟩

end GeneralTrace

section Pair

open WallSolution

def high (n : ℕ) [NeZero n] (g : Space) : EndpointAlg n :=
  shape n (2*gap) (2*gap) a (shapeMap gap_pos.le n g)

def low (q : ℕ) [NeZero q] (g : Space) : EndpointAlg q :=
  RemoteLayer.position q (2*gap) (2*gap) a (shapeMap gap_pos.le (q+1) g)

def tangent (q : ℕ) [NeZero q] (g : Space) : EndpointAlg q :=
  RemoteLayer.velocity q (2*gap) (2*gap) a (shapeMap gap_pos.le (q+1) g)

theorem high_zero (n : ℕ) [NeZero n] : high n 0 = mode n 1 radius := by
  rw [high, map_zero, shape_zero]
  rfl

theorem low_zero (q : ℕ) [NeZero q] : low q 0 = mode q 1 radius := by
  rw [low, map_zero, RemoteLayer.position_zero]
  rfl

theorem high_analytic (n : ℕ) [NeZero n] : AnalyticAt ℝ (high n) 0 :=
  (shape_analyticAt n (2*gap) (2*gap) a _).comp ((shapeMap gap_pos.le n).analyticAt 0)

theorem low_analytic (q : ℕ) [NeZero q] : AnalyticAt ℝ (low q) 0 :=
  (RemoteLayer.position_analytic q (2*gap) (2*gap) a _).comp
    ((shapeMap gap_pos.le (q+1)).analyticAt 0)

theorem tangent_analytic (q : ℕ) [NeZero q] : AnalyticAt ℝ (tangent q) 0 :=
  (RemoteLayer.velocity_analytic q (2*gap) (2*gap) a _).comp
    ((shapeMap gap_pos.le (q+1)).analyticAt 0)

theorem high_eval (n : ℕ) [NeZero n] (g : Space) (θ : ℝ) :
    eval n θ (high n g) = point gap a n g (2*gap) θ := by
  rw [high, eval_shape n _ _ a _ θ end_mem, shapeMap_coeff]
  rfl

theorem low_eval (q : ℕ) [NeZero q] (g : Space) (θ : ℝ) :
    eval q θ (low q g) = point gap a (q+1) g (2*gap) θ := by
  rw [low, RemoteLayer.position_eval q _ _ a _ θ end_mem, shapeMap_coeff]
  rfl

theorem tangent_eval (q : ℕ) [NeZero q] (g : Space) (θ : ℝ) :
    eval q θ (tangent q g) = WarpPullback.vel a
      (WarpCylinder.coeff gap (q+1) g) (2*gap) θ := by
  rw [tangent, RemoteLayer.velocity_eval q _ _ a _ θ end_mem, shapeMap_coeff]
  rfl

variable {q : ℕ} [NeZero q]

def value (_hq : 4 ≤ q+1) (g : Space) (f : LogCircleL2) : EndpointAlg (q+1) :=
  tracePart (q+1) false (high (q+1)) (g,f) + tracePart (q+1) true (high (q+1)) (g,f)

def slope (_hq : 4 ≤ q+1) (g : Space) (f : LogCircleL2) : EndpointAlg q :=
  slopePart (q+1) false (low q) (tangent q) (g,f) +
    slopePart (q+1) true (low q) (tangent q) (g,f)

omit [NeZero q] in
theorem value_analytic (hq : 4 ≤ q+1) (f : LogCircleL2) :
    AnalyticAt ℝ (fun p : Params ↦ value hq p.1 p.2) (0,f) :=
  (tracePart_analytic hq false f (high_analytic (q+1)) (high_zero (q+1))).fun_add
    (tracePart_analytic hq true f (high_analytic (q+1)) (high_zero (q+1)))

theorem slope_analytic (hq : 4 ≤ q+1) (f : LogCircleL2) :
    AnalyticAt ℝ (fun p : Params ↦ slope hq p.1 p.2) (0,f) :=
  (slopePart_analytic hq false f (low_analytic q) (low_zero q) (tangent_analytic q)).fun_add
    (slopePart_analytic hq true f (low_analytic q) (low_zero q) (tangent_analytic q))

/-- The same pair supplies both the end value and the physical radial derivative.
The low-order input is exactly the derivative in the conformal cylinder coordinate. -/
theorem eventually_data (hq : 4 ≤ q+1) (f : LogCircleL2) :
    ∀ᶠ p : Params in 𝓝 (0,f), ∀ θ : ℝ,
      AnalyticAt ℝ (WallObservation.field hq p.1 p.2) (point gap a (q+1) p.1 (2*gap) θ) ∧
      eval (q+1) θ (value hq p.1 p.2) =
        WallObservation.field hq p.1 p.2 (point gap a (q+1) p.1 (2*gap) θ) ∧
      eval q θ (slope hq p.1 p.2) = WarpPullback.Ux a (WarpCylinder.coeff gap (q+1) p.1)
        (WallObservation.field hq p.1 p.2) (2*gap) θ := by
  filter_upwards [eventually_tracePart hq false f (high_analytic (q+1)) (high_zero (q+1)),
    eventually_tracePart hq true f (high_analytic (q+1)) (high_zero (q+1)),
    eventually_slopePart hq false f (low_analytic q) (low_zero q) (tangent q),
    eventually_slopePart hq true f (low_analytic q) (low_zero q) (tangent q)] with p h₁ h₂ h₃ h₄ θ
  obtain ⟨ha, hu⟩ := h₃ θ
  obtain ⟨hb, hv⟩ := h₄ θ
  rw [low_eval] at ha hb hu hv
  rw [field_eq hq p]
  refine ⟨ha.add hb, ?_, ?_⟩
  · change eval (q+1) θ (tracePart (q+1) false (high (q+1)) p +
      tracePart (q+1) true (high (q+1)) p) = _
    rw [map_add, h₁ θ, h₂ θ, high_eval, Pi.add_apply]
  · change eval q θ (slopePart (q+1) false (low q) (tangent q) p +
      slopePart (q+1) true (low q) (tangent q) p) =
        fderiv ℝ (component (q+1) false p + component (q+1) true p)
          (point gap a (q+1) p.1 (2*gap) θ) _
    rw [map_add, hu, hv, tangent_eval, fderiv_add ha.differentiableAt hb.differentiableAt]
    rfl

end Pair

end FPW.RemoteWall
