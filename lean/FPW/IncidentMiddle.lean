import FPW.IncidentEndpoint

/-!
# Middle contour of the regular incident field

The endpoint algebra has a bounded map into continuous periodic functions.
On the actual middle contour this gives the undifferentiated trace, and
for the dipole input it recovers the physical first variation.
-/

noncomputable section

namespace FPW.IncidentMiddle

open Filter Set Topology ModeBanach RegularInput IncidentEndpoint
open scoped Real

local instance : Fact (0 < (2 : ℝ) * π) := ⟨by positivity⟩

variable {R L x r : ℝ} {q : ℕ} [NeZero q]

private def linear (q : ℕ) [NeZero q] : EndpointAlg q →ₗ[ℂ] C(LogTheta, ℂ) where
  toFun := EndpointAlg.circle
  map_add' U V := by
    ext t
    obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective t
    rw [ContinuousMap.add_apply, EndpointAlg.circle_apply, EndpointAlg.circle_apply,
      EndpointAlg.circle_apply, map_add]
  map_smul' c U := by
    ext t
    obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective t
    rw [ContinuousMap.smul_apply, EndpointAlg.circle_apply, EndpointAlg.circle_apply,
      RingHom.id_apply, map_smul]

def trace (q : ℕ) [NeZero q] : EndpointAlg q →L[ℂ] C(LogTheta, ℂ) :=
  (linear q).mkContinuous (EndpointAlg.factor q) fun U => by
    apply (ContinuousMap.norm_le _ (mul_nonneg (EndpointAlg.factor_pos q).le
      (norm_nonneg U))).mpr
    intro t
    obtain ⟨θ,rfl⟩ := QuotientAddGroup.mk_surjective t
    change ‖EndpointAlg.circle U (θ : LogTheta)‖ ≤ _
    rw [EndpointAlg.circle_apply, mul_comm]
    exact EndpointAlg.norm_eval_le _ _ _

theorem trace_apply (U : EndpointAlg q) (θ : ℝ) :
    trace q U (θ : LogTheta) = EndpointAlg.eval q θ U :=
  EndpointAlg.circle_apply U θ

def circleValue (hL : 0 ≤ L) (q : ℕ) [NeZero q] (R x a : ℝ) (g : Space) :
    V →L[ℂ] C(LogTheta, ℂ) := (trace q).comp (value hL q R x a g)

theorem circleValue_analytic (hL : 0 ≤ L) (q : ℕ) [NeZero q] (hr : |r| * Real.exp x < R) :
    AnalyticAt ℝ (circleValue hL q R x r) 0 :=
  (((ContinuousLinearMap.compL ℂ V (EndpointAlg q) C(LogTheta, ℂ) (trace q)).restrictScalars
    ℝ).analyticAt _).comp (value_analytic hL q hr)

theorem circleValue_real (hL : 0 ≤ L) (q : ℕ) [NeZero q] (hx : x ∈ Icc 0 (2*L))
    (hr : |r| * Real.exp x < R) :
    ∀ᶠ g in 𝓝 (0 : Space), ∀ v, ∀ θ : ℝ, circleValue hL q R x r g v (θ : LogTheta) =
      evaluate R v (WallSolution.point L r q g x θ) := by
  filter_upwards [value_val hL q hx hr] with g hg v θ
  rw [circleValue, ContinuousLinearMap.comp_apply, trace_apply, hg v θ]

open WallVariation (gap gap_eq gap_pos a b incoming incident moving)

def middle (q : ℕ) [NeZero q] (R : ℝ) := circleValue gap_pos.le q R gap a

private theorem budget (hr : b < R) : |a| * Real.exp gap < R := by
  rwa [abs_of_pos besselJ1_first_two.1, gap_eq]

private theorem middle_mem : gap ∈ Icc 0 (2 * gap) := ⟨gap_pos.le, by linarith [gap_pos]⟩

theorem middle_analytic (q : ℕ) [NeZero q] (hr : b < R) : AnalyticAt ℝ (middle q R) 0 :=
  circleValue_analytic _ q (budget hr)

theorem middle_val (hq : 4 ≤ q) (hr : b < R) :
    ∀ᶠ g in 𝓝 (0 : Space), ∀ v t,
      middle q R g v t = evaluate R v (moving b gap q g t) := by
  filter_upwards [circleValue_real gap_pos.le q middle_mem (budget hr)] with g hg v t
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective t
  rw [middle, hg v θ, WallVariation.moving_outer hq, WallSolution.point]

theorem middle_base (hq : 4 ≤ q) (hr : b < R) :
    ∀ᶠ g in 𝓝 (0 : Space), ⇑(middle q R g (base R)) = incoming b gap q g := by
  have hR : 0 < R := (besselJ1_first_two.1.trans besselJ1_first_two.2.1).trans hr
  filter_upwards [middle_val hq hr, axis_eventually gap_pos.le q (budget hr)] with g hg ht
  funext t
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective t
  rw [hg, incoming, WallVariation.moving_outer hq, evaluate_base]
  have hx := ht.eval_lt hR θ
  rw [axis_val gap_pos.le q a middle_mem g θ] at hx
  exact hx

theorem middle_coeff_deriv (hq : 4 ≤ q) (hr : b < R) (g : Space) (j : ℤ) :
    HasDerivAt (fun t : ℝ => fourierCoeff (middle q R (t • g) (base R)) j)
      (fourierCoeff (incident b gap gap q g) j) 0 := by
  have hb : 0 < b := besselJ1_first_two.1.trans besselJ1_first_two.2.1
  apply (WallVariation.incoming_coeff_deriv hb besselJ1_first_two.2.2.2.1
    middle_mem hq g j).congr_of_eventuallyEq
  have ht : Tendsto (fun t : ℝ => t • g) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_id.smul (continuous_const (y := g))).tendsto (0 : ℝ)
  filter_upwards [ht.eventually (middle_base hq hr)] with t h
  rw [h]

end FPW.IncidentMiddle
