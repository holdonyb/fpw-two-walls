import FPW.HankelPhysical
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Analytic decomposition of the outgoing layer near the diagonal

Write the radial equation in the squared distance. The singular term is
one fixed logarithm times the regular entire solution. The remaining
Taylor coefficients contain the harmonic numbers. We derive the
expansion from the radial equation and the physical normalization.
-/

noncomputable section
namespace FPW.WallLayerKernel
open Filter Set Complex FormalMultilinearSeries
open scoped Real Topology ENNReal NNReal Nat

/-! ## Coefficients in the squared radius -/

def harmonic (n : ℕ) : ℂ := ∑ i ∈ Finset.range n, ((i : ℂ) + 1)⁻¹

theorem harmonic_zero : harmonic 0 = 0 := by simp [harmonic]

theorem harmonic_succ (n : ℕ) : harmonic (n + 1) = harmonic n + ((n : ℂ) + 1)⁻¹ :=
  Finset.sum_range_succ _ _

theorem harmonic_bound (n : ℕ) : ‖harmonic n‖ ≤ (n : ℝ) := by
  induction n with
  | zero => simp [harmonic_zero]
  | succ n ih =>
    rw [harmonic_succ, Nat.cast_succ]
    apply (norm_add_le _ _).trans
    refine add_le_add ih ?_
    rw [norm_inv, ← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ]
    exact inv_le_one_of_one_le₀ (by simp)

def jCoeff (n : ℕ) : ℂ := (-1 / 4 : ℂ) ^ n / (n.factorial : ℂ) ^ 2

def eCoeff (n : ℕ) : ℂ := (hankelConstant - harmonic n) * jCoeff n

def tailCoeff (n : ℕ) : ℂ := jCoeff (n + 1)

theorem jCoeff_zero : jCoeff 0 = 1 := by simp [jCoeff]

theorem eCoeff_zero : eCoeff 0 = hankelConstant := by simp [eCoeff, harmonic_zero, jCoeff_zero]

theorem jCoeff_rec (n : ℕ) :
    (n + 1 : ℂ) ^ 2 * jCoeff (n + 1) = -(jCoeff n) / 4 := by
  have hn : (n : ℂ) + 1 ≠ 0 := by rw [← Nat.cast_succ]; exact_mod_cast Nat.succ_ne_zero n
  rw [jCoeff, jCoeff, Nat.factorial_succ, pow_succ]
  push_cast
  field_simp
  ring

theorem eCoeff_rec (n : ℕ) :
    (n + 1 : ℂ) ^ 2 * eCoeff (n + 1) = -(eCoeff n) / 4 - (n + 1 : ℂ) * jCoeff (n + 1) := by
  have hn : (n : ℂ) + 1 ≠ 0 := by rw [← Nat.cast_succ]; exact_mod_cast Nat.succ_ne_zero n
  rw [eCoeff, eCoeff, harmonic_succ, ← sub_sub, sub_mul, mul_sub,
    mul_left_comm _ (hankelConstant - harmonic n), jCoeff_rec]
  congr 1
  · ring
  · field_simp

theorem jCoeff_norm (n : ℕ) : ‖jCoeff n‖ ≤ 1 / (n.factorial : ℝ) ^ 2 := by
  rw [jCoeff, norm_div, norm_pow, norm_pow, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right
    (pow_le_one₀ (norm_nonneg _) (by norm_num)) (by positivity)

/-- A uniform majorant sufficient for entire convergence in any unital
complex Banach algebra of norm one. -/
def Majorized (c : ℕ → ℂ) := ∃ C : ℝ, ∀ n, ‖c n‖ ≤ C / (n.factorial : ℝ)

private theorem fact_one (n : ℕ) : 1 ≤ (n.factorial : ℝ) := by
  exact_mod_cast Nat.factorial_pos n

theorem jCoeff_majorized : Majorized jCoeff := by
  refine ⟨1, fun n => (jCoeff_norm n).trans ?_⟩
  exact one_div_le_one_div_of_le (by positivity) (le_self_pow₀ (fact_one n) (by norm_num))

theorem eCoeff_majorized : Majorized eCoeff := by
  refine ⟨‖hankelConstant‖ + 1, fun n => ?_⟩
  have hf : (n : ℝ) ≤ n.factorial := by exact_mod_cast Nat.self_le_factorial n
  have h₁ := mul_le_mul_of_nonneg_left (fact_one n) (norm_nonneg hankelConstant)
  rw [eCoeff, norm_mul]
  calc
    _ ≤ (‖hankelConstant‖ + n) * (1 / (n.factorial : ℝ) ^ 2) :=
      mul_le_mul ((norm_sub_le _ _).trans (add_le_add le_rfl (harmonic_bound n)))
        (jCoeff_norm n) (norm_nonneg _) (by positivity)
    _ ≤ _ := by field_simp; linarith only [h₁, hf]

theorem tailCoeff_majorized : Majorized tailCoeff := by
  refine ⟨1, fun n => (jCoeff_norm (n + 1)).trans ?_⟩
  apply one_div_le_one_div_of_le (by positivity)
  have h : (n.factorial : ℝ) ≤ (n + 1).factorial := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ n)
  exact h.trans (le_self_pow₀ (fact_one _) (by norm_num))

section Entire
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A]
  [CompleteSpace A] {c : ℕ → ℂ}

theorem Majorized.radius (hc : Majorized c) (A : Type*) [NormedRing A]
    [NormedAlgebra ℂ A] [NormOneClass A] : (ofScalars A c).radius = ⊤ := by
  obtain ⟨C, h⟩ := hc
  apply radius_eq_top_of_summable_norm
  intro r
  refine .of_nonneg_of_le (fun n => by positivity)
    (fun n => ?_) ((Real.summable_pow_div_factorial (r : ℝ)).mul_left C)
  rw [ofScalars_norm]
  exact (mul_le_mul_of_nonneg_right (h n) (by positivity)).trans_eq (by ring)

theorem Majorized.series (hc : Majorized c) :
    HasFPowerSeriesOnBall (ofScalarsSum c : A → A) (ofScalars A c) 0 ⊤ := by
  rw [← hc.radius A]
  exact (ofScalars A c).hasFPowerSeriesOnBall (by rw [hc.radius A]; simp)

theorem Majorized.analytic (hc : Majorized c) (x : A) :
    AnalyticAt ℂ (ofScalarsSum c) x :=
  hc.series.analyticAt_of_mem (by simp)

theorem Majorized.hasSum (hc : Majorized c) (x : A) :
    HasSum (fun n => c n • x ^ n) (ofScalarsSum c x) := by
  simpa only [ofScalars_apply_eq, zero_add] using
    hc.series.hasSum (y := x) (by simp)

end Entire

def dCoeff (c : ℕ → ℂ) (n : ℕ) := (n + 1 : ℂ) * c (n + 1)

theorem series_deriv {f : ℂ → ℂ} {c : ℕ → ℂ}
    (hf : HasFPowerSeriesOnBall f (ofScalars ℂ c) 0 ⊤) :
    HasFPowerSeriesOnBall (deriv f) (ofScalars ℂ (dCoeff c)) 0 ⊤ := by
  convert! (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).comp_hasFPowerSeriesOnBall hf.fderiv
  ext n
  simp [dCoeff]

theorem scalar_sum {f : ℂ → ℂ} {c : ℕ → ℂ}
    (hf : HasFPowerSeriesOnBall f (ofScalars ℂ c) 0 ⊤) (z : ℂ) :
    HasSum (fun n => c n * z ^ n) (f z) := by
  simpa only [ofScalars_apply_eq, smul_eq_mul, zero_add] using hf.hasSum (y := z) (by simp)

theorem radial_sum {f : ℂ → ℂ} {c : ℕ → ℂ}
    (hf : HasFPowerSeriesOnBall f (ofScalars ℂ c) 0 ⊤) (z : ℂ) :
    HasSum (fun n : ℕ => (n + 1 : ℂ) ^ 2 * c (n + 1) * z ^ n)
      (z * deriv (deriv f) z + deriv f z) := by
  have h₁ := scalar_sum (series_deriv hf) z
  have h₂ := (scalar_sum (series_deriv (series_deriv hf)) z).mul_left z
  have h₃ : HasSum (fun n : ℕ => (n : ℂ) * dCoeff c n * z ^ n) (z * deriv (deriv f) z) := by
    have hs : HasSum (fun n => ((n + 1 : ℕ) : ℂ) * dCoeff c (n + 1) * z ^ (n + 1))
        (z * deriv (deriv f) z) := by
      refine h₂.congr_fun fun n => ?_
      simp only [dCoeff, Nat.cast_succ, pow_succ]
      ring
    simpa using (hasSum_nat_add_iff (f := fun n : ℕ => (n : ℂ) * dCoeff c n * z ^ n) 1).mp hs
  refine (h₃.add h₁).congr_fun fun n => ?_
  unfold dCoeff
  ring

def J : ℂ → ℂ := ofScalarsSum jCoeff
def E : ℂ → ℂ := ofScalarsSum eCoeff
def Jtail : ℂ → ℂ := ofScalarsSum tailCoeff

theorem J_series : HasFPowerSeriesOnBall J (ofScalars ℂ jCoeff) 0 ⊤ := jCoeff_majorized.series
theorem E_series : HasFPowerSeriesOnBall E (ofScalars ℂ eCoeff) 0 ⊤ := eCoeff_majorized.series

theorem J_analytic (z : ℂ) : AnalyticAt ℂ J z := jCoeff_majorized.analytic z
theorem E_analytic (z : ℂ) : AnalyticAt ℂ E z := eCoeff_majorized.analytic z
theorem Jtail_analytic (z : ℂ) : AnalyticAt ℂ Jtail z := tailCoeff_majorized.analytic z

theorem J_zero : J 0 = 1 := by
  simpa only [ofScalars_apply_eq, pow_zero, smul_eq_mul, mul_one, jCoeff_zero]
    using (J_series.coeff_zero fun _ => (0 : ℂ)).symm

theorem E_zero : E 0 = hankelConstant := by
  simpa only [ofScalars_apply_eq, pow_zero, smul_eq_mul, mul_one, eCoeff_zero]
    using (E_series.coeff_zero fun _ => (0 : ℂ)).symm

theorem J_eq (z : ℂ) : J z = 1 + z * Jtail z := by
  have h := (scalar_sum (f := Jtail) tailCoeff_majorized.series z).mul_left z
  have h' : HasSum (fun n => jCoeff (n + 1) * z ^ (n + 1)) (z * Jtail z) := by
    refine h.congr_fun fun n => ?_
    rw [tailCoeff, pow_succ]
    ring
  rw [add_comm]
  apply (scalar_sum J_series z).unique
  simpa [jCoeff_zero] using (hasSum_nat_add_iff (f := fun n => jCoeff n * z ^ n) 1).mp h'

theorem J_ode (z : ℂ) : z * deriv (deriv J) z + deriv J z = -J z / 4 := by
  apply (radial_sum J_series z).unique
  rw [show -J z / 4 = (-1 / 4) * J z by ring]
  refine ((scalar_sum J_series z).mul_left _).congr_fun fun n => ?_
  rw [jCoeff_rec]
  ring

theorem E_ode (z : ℂ) : z * deriv (deriv E) z + deriv E z = -E z / 4 - deriv J z := by
  apply (radial_sum E_series z).unique
  rw [show -E z / 4 = (-1 / 4) * E z by ring]
  refine (((scalar_sum E_series z).mul_left _).sub
    (scalar_sum (series_deriv J_series) z)).congr_fun fun n => ?_
  rw [eCoeff_rec, dCoeff]
  ring

/-! ## Uniqueness from the regular energy at the origin -/

/-- The singular coefficient in the ODE is dissipative as the radius
increases. This avoids extending a uniqueness theorem across radius zero. -/
theorem radial_unique {u v : ℝ → ℂ}
    (h : ∀ r : ℝ, 0 < r → HasDerivAt u (v r) r)
    (h' : ∀ r : ℝ, 0 < r → HasDerivAt v (-u r - v r / r) r)
    (hu : Tendsto u (𝓝[>] 0) (𝓝 0)) (hv : Tendsto v (𝓝[>] 0) (𝓝 0))
    {r : ℝ} (hr : 0 < r) : u r = 0 := by
  let en (s : ℝ) := ‖u s‖ ^ 2 + ‖v s‖ ^ 2
  have hd (s : ℝ) (hs : 0 < s) : HasDerivAt en (-(2 / s) * ‖v s‖ ^ 2) s := by
    have he : v s / (s : ℂ) = s⁻¹ • v s := by rw [Complex.real_smul, ofReal_inv]; ring
    convert! (h s hs).norm_sq.add (h' s hs).norm_sq using 1
    rw [he, inner_sub_right, inner_neg_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm (u s) (v s)]
    ring
  have hm : AntitoneOn en (Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi (0 : ℝ))
    · exact fun s hs => (hd s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have ht : 0 < s := interior_subset hs
      rw [(hd s ht).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)
  have he : Tendsto en (𝓝[>] 0) (𝓝 0) := by
    simpa only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add] using
      (hu.norm.pow 2).add (hv.norm.pow 2)
  have he' : en r ≤ 0 := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds he ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with s hs hs'
    exact hm hs hr (le_of_lt hs')
  have hz : ‖u r‖ ^ 2 ≤ 0 := (le_add_of_nonneg_right (sq_nonneg _)).trans he'
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hz (sq_nonneg _)))

def value (f : ℂ → ℂ) (r : ℝ) : ℂ := f ((r : ℂ) ^ 2)
def slope (f : ℂ → ℂ) (r : ℝ) : ℂ := 2 * (r : ℂ) * deriv f ((r : ℂ) ^ 2)

private theorem real_deriv (r : ℝ) : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 r := by
  simpa only [ofReal_one] using (hasDerivAt_id' r).ofReal_comp

theorem value_deriv {f : ℂ → ℂ} (hf : ∀ z, AnalyticAt ℂ f z) (r : ℝ) :
    HasDerivAt (value f) (slope f r) r := by
  have hq : HasDerivAt (fun s : ℝ => (s : ℂ) ^ 2) (2 * (r : ℂ)) r := by
    simpa [Pi.pow_def] using (real_deriv r).pow 2
  unfold slope
  rw [mul_comm]
  exact (hf _).differentiableAt.hasDerivAt.comp r hq

theorem slope_deriv {f : ℂ → ℂ} (hf : ∀ z, AnalyticAt ℂ f z) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (slope f)
      (4 * ((r : ℂ) ^ 2 * deriv (deriv f) ((r : ℂ) ^ 2) + deriv f ((r : ℂ) ^ 2)) -
        slope f r / (r : ℂ)) r := by
  have h := ((real_deriv r).const_mul (2 : ℂ)).mul
    (value_deriv (f := deriv f) (fun z => (hf z).deriv) r)
  convert! h using 1
  unfold slope value
  have hn := Complex.ofReal_ne_zero.mpr hr.ne'
  field_simp
  ring

theorem slope_J_deriv {r : ℝ} (hr : 0 < r) :
    HasDerivAt (slope J) (-value J r - slope J r / (r : ℂ)) r := by
  have h := slope_deriv J_analytic hr
  rw [J_ode, show 4 * (-J ((r : ℂ) ^ 2) / 4) = -value J r by unfold value; ring] at h
  exact h

theorem slope_E_deriv {r : ℝ} (hr : 0 < r) :
    HasDerivAt (slope E)
      (-value E r - 4 * deriv J ((r : ℂ) ^ 2) - slope E r / (r : ℂ)) r := by
  have h := slope_deriv E_analytic hr
  rw [E_ode] at h
  convert! h using 1
  unfold value
  ring

theorem value_limit {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    Tendsto (value f) (𝓝[>] 0) (𝓝 (f 0)) := by
  have h : Tendsto (fun r : ℝ => (r : ℂ) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((real_deriv 0).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))).pow 2
  exact hf.continuousAt.tendsto.comp h

theorem slope_limit {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    Tendsto (slope f) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (real_deriv 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have h' := (h.const_mul 2).mul (value_limit hf.deriv)
  rw [mul_zero, zero_mul] at h'
  exact h'

/-- Agreement with the angular integral fixes the regular solution. -/
theorem J_bessel {r : ℝ} (hr : 0 < r) : J ((r : ℂ) ^ 2) = (besselJ0 r : ℂ) := by
  let u := fun s : ℝ => value J s - (besselJ0 s : ℂ)
  let v := fun s : ℝ => slope J s - (-(besselJ1 s : ℂ))
  apply sub_eq_zero.mp
  apply radial_unique (u := u) (v := v) _ _ _ _ hr
  · intro s _
    simpa only [u, v, Pi.sub_def, ofReal_neg] using (value_deriv J_analytic s).sub
      (hasDerivAt_besselJ0 s).ofReal_comp
  · intro s hs
    convert! (slope_J_deriv hs).sub (hasDerivAt_besselJ1 hs.ne').ofReal_comp.neg using 1
    dsimp [u, v]
    push_cast
    ring
  · have h := (value_limit (J_analytic 0)).sub
      ((hasDerivAt_besselJ0 0).ofReal_comp.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0)))
    simpa only [J_zero, besselJ0_zero, ofReal_one, sub_self] using h
  · have h := (slope_limit (J_analytic 0)).sub
      ((hasDerivAt_besselJ1_integral 0).ofReal_comp.neg.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0)))
    simpa only [v, Pi.neg_apply, besselJ1_zero, ofReal_zero, neg_zero, sub_zero] using h

def model (r : ℝ) : ℂ := value J r * (Real.log r : ℂ) + value E r

def modelD (r : ℝ) : ℂ :=
  slope J r * (Real.log r : ℂ) + value J r / (r : ℂ) + slope E r

theorem model_deriv {r : ℝ} (hr : 0 < r) : HasDerivAt model (modelD r) r := by
  convert! ((value_deriv J_analytic r).mul
    (Real.hasDerivAt_log hr.ne').ofReal_comp).add (value_deriv E_analytic r) using 1
  rw [modelD, ofReal_inv, div_eq_mul_inv]

theorem modelD_deriv {r : ℝ} (hr : 0 < r) :
    HasDerivAt modelD (-model r - modelD r / r) r := by
  have hn := ofReal_ne_zero.mpr hr.ne'
  have h := ((slope_J_deriv hr).mul (Real.hasDerivAt_log hr.ne').ofReal_comp).add
    ((value_deriv J_analytic r).div (real_deriv r) hn)
  convert! h.add (slope_E_deriv hr) using 1
  rw [modelD, model, slope, ofReal_inv]
  field_simp
  ring

private theorem r_limit : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  simpa using (real_deriv 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))

private theorem log_limit : Tendsto (fun r : ℝ => Real.log r * r) (𝓝[>] 0) (𝓝 0) := by
  simpa only [Real.rpow_one] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one

private theorem clog_limit :
    Tendsto (fun r : ℝ => (Real.log r : ℂ) * r) (𝓝[>] 0) (𝓝 0) := by
  simpa only [Function.comp_def, ofReal_mul, ofReal_zero] using
    Complex.continuous_ofReal.continuousAt.tendsto.comp log_limit

theorem model_log_limit :
    Tendsto (fun r : ℝ => model r - (Real.log r : ℂ)) (𝓝[>] 0) (𝓝 hankelConstant) := by
  have h := ((clog_limit.mul r_limit).mul (value_limit (Jtail_analytic 0))).add
    (value_limit (E_analytic 0))
  rw [zero_mul, zero_mul, zero_add, E_zero] at h
  refine h.congr' (Eventually.of_forall fun r => ?_)
  dsimp only [model, value]
  rw [J_eq]
  ring

theorem modelD_limit :
    Tendsto (fun r : ℝ => modelD r - (1 : ℂ) / r) (𝓝[>] 0) (𝓝 0) := by
  have h := (((clog_limit.const_mul 2).mul (value_limit (J_analytic 0).deriv)).add
    (r_limit.mul (value_limit (Jtail_analytic 0)))).add (slope_limit (E_analytic 0))
  simp only [mul_zero, zero_mul, zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hn := ofReal_ne_zero.mpr (show 0 < r from hr).ne'
  dsimp only [modelD, value, slope]
  rw [J_eq]
  field_simp
  ring

theorem hankelD_limit :
    Tendsto (fun r : ℝ => hankel0D r - (1 : ℂ) / r) (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h₁ : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h := (h₁.add log_limit.abs).const_mul hankelLogBound
  rw [abs_zero, zero_add, mul_zero] at h
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ h
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)]
    with r hr hr'
  have hr₀ : 0 < r := hr
  refine (hankel0D_near hr₀ (le_of_lt hr')).trans_eq ?_
  rw [abs_mul, abs_of_pos hr₀]
  ring

theorem hankel_model {r : ℝ} (hr : 0 < r) : hankel0 r = model r := by
  apply sub_eq_zero.mp
  apply radial_unique (u := fun s => hankel0 s - model s)
    (v := fun s => hankel0D s - modelD s) _ _ _ _ hr
  · intro s hs
    exact (hasDerivAt_hankel0 hs).sub (model_deriv hs)
  · intro s hs
    have hn := ofReal_ne_zero.mpr hs.ne'
    have ho : hankel0DD s = -hankel0 s - hankel0D s / (s : ℂ) := by
      apply (mul_left_cancel₀ hn)
      have h := hankel0_ode hs
      rw [mul_sub, mul_div_cancel₀ _ hn]
      linear_combination h
    convert! (hasDerivAt_hankel0D hs).sub (modelD_deriv hs) using 1
    rw [ho]
    ring
  · simpa only [sub_sub_sub_cancel_right, sub_self] using hankel0_log_limit.sub model_log_limit
  · simpa only [sub_sub_sub_cancel_right, sub_zero] using hankelD_limit.sub modelD_limit

/-- Expansion for the kernel normalized to the actual outgoing wave. -/
theorem physical_split {r : ℝ} (hr : 0 < r) :
    physicalH0 r = hankelLogFactor *
      (J ((r : ℂ) ^ 2) * (Real.log r : ℂ) + E ((r : ℂ) ^ 2)) := by
  rw [physicalH0, hankel_model hr]
  rfl

theorem physical_sqrt {r : ℝ} (hr : 0 < r) :
    physicalH0 (Real.sqrt r) =
      (Complex.I / (π : ℂ)) * (Real.log r : ℂ) * J (r : ℂ) + hankelLogFactor * E (r : ℂ) := by
  rw [physical_split (Real.sqrt_pos.mpr hr), ← ofReal_pow, Real.sq_sqrt hr.le,
    Real.log_sqrt hr.le, hankelLogFactor]
  push_cast
  ring


end FPW.WallLayerKernel
