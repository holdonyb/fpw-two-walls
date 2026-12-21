import FPW.RegularRadial
import FPW.IncidentWallBasis
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Reading a single angular mode and the terminal direction

All traces use the ordinary integral on the real angular parameter. The
radial direction is the clockwise quarter turn of the positive tangent,
including at the end of the closed cylinder.
-/

noncomputable section

namespace FPW.IncidentAngular

open IncidentWallBasis Set Filter Metric Topology
open scoped Real

private def meanLinear (n : ℤ) : B →ₗ[ℂ] ℂ where
  toFun f := RegularFourier.mean n f
  map_add' f g := by
    have hf : Continuous (fun t => RegularFourier.weight n t * f t) :=
      (RegularFourier.continuous_weight n).mul f.continuous
    have hg : Continuous (fun t => RegularFourier.weight n t * g t) :=
      (RegularFourier.continuous_weight n).mul g.continuous
    simp only [RegularFourier.mean, BoundedContinuousFunction.add_apply, mul_add]
    rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
      add_div]
  map_smul' z f := by
    simp only [RegularFourier.mean, BoundedContinuousFunction.smul_apply, smul_eq_mul,
      RingHom.id_apply, mul_left_comm _ z]
    rw [intervalIntegral.integral_const_mul, mul_div_assoc]

def mean (n : ℤ) : B →L[ℂ] ℂ :=
  (meanLinear n).mkContinuous 1 fun f => by
    rw [one_mul]
    exact RegularFourier.mean_norm_le n f.norm_coe_le_norm

theorem mean_apply (n : ℤ) (f : B) : mean n f = RegularFourier.mean n f := rfl

theorem mean_norm_le (n : ℤ) : ‖mean n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    rw [one_mul]
    exact RegularFourier.mean_norm_le n f.norm_coe_le_norm

theorem mean_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {f : E → B} (hf : AnalyticAt ℝ f p) (n : ℤ) :
    AnalyticAt ℝ (fun q => mean n (f q)) p :=
  (((mean n).restrictScalars ℝ).analyticAt _).comp hf

variable {L x a R : ℝ} {s : ℕ}

def radial (a : ℝ) (hx : x ∈ Icc 0 (2*L)) (hs : 4 ≤ s)
    (g : ModeBanach.Space) : B := (-Complex.I) • X' a hx hs g

theorem radial_val (a : ℝ) (hx : x ∈ Icc 0 (2*L)) (hs : 4 ≤ s)
    (g : ModeBanach.Space) (t : ℝ) :
    radial a hx hs g t =
      WarpCylinder.P₁ a (WarpCylinder.coeff L s g) (WarpCylinder.coord x t) :=
  outward_vector a hx hs g t

theorem radial_analytic (a : ℝ) (hx : x ∈ Icc 0 (2*L)) (hs : 4 ≤ s)
    (g : ModeBanach.Space) : AnalyticAt ℝ (radial a hx hs) g :=
  (((-Complex.I) • (ContinuousLinearMap.id ℝ B))).analyticAt _
    |>.comp (X'_analyticAt a hx hs g)

theorem X_zero_lt (hx : x ∈ Icc 0 (2*L)) (hs : 4 ≤ s)
    (h : |a| * Real.exp x < R) : ‖X a hx hs 0‖ < R := by
  rw [X, map_zero, add_zero]
  exact (base_norm a x).trans_lt h

theorem X_eventually_lt (hx : x ∈ Icc 0 (2*L)) (hs : 4 ≤ s)
    (h : |a| * Real.exp x < R) :
    ∀ᶠ g in 𝓝 (0 : ModeBanach.Space), ‖X a hx hs g‖ < R :=
  (X_analyticAt a hx hs 0).continuousAt.norm.eventually (gt_mem_nhds (X_zero_lt hx hs h))

theorem X_eventually_all_lt (L : ℝ) (hs : 4 ≤ s) (h : |a| * Real.exp (2*L) < R) :
    ∀ᶠ g in 𝓝 (0 : ModeBanach.Space), ∀ x : ℝ, ∀ hx : x ∈ Icc 0 (2*L), ‖X a hx hs g‖ < R := by
  filter_upwards [eventually_reading_small a L hs (sub_pos.mpr h)] with g hg x hx
  have hd : ‖X a hx hs g - base a x‖ < R - |a| * Real.exp (2 * L) := by
    have he := hg x hx
    rw [Prod.norm_def] at he
    exact (le_max_left _ _).trans_lt he
  have hb := (base_norm a x).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx.2) (abs_nonneg a))
  exact (norm_le_norm_sub_add (X a hx hs g) (base a x)).trans_lt (by linarith)

end FPW.IncidentAngular
