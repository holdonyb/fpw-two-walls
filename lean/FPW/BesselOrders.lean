import FPW.BesselJ

/-!
# Poisson moments and the radial Bessel ladder

A positive normalizing integral removes the odd double factorial.  The
normalizing factor makes the leading power explicit for all orders n.
Only the derivative in x and a periodic integration by parts are needed.
-/

noncomputable section

namespace FPW

open Filter MeasureTheory Topology
open scoped Real

def besselMoment (n : ℕ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..2 * π, Real.sin t ^ (2 * n) * Real.cos (x * Real.cos t)

theorem besselMoment_zero (n : ℕ) :
    besselMoment n 0 = ∫ t in (0 : ℝ)..2 * π, Real.sin t ^ (2 * n) := by
  simp [besselMoment]

theorem besselMoment_zero_succ (n : ℕ) :
    besselMoment (n + 1) 0 =
      (2 * (n : ℝ) + 1) / (2 * n + 2) * besselMoment n 0 := by
  rw [besselMoment_zero, besselMoment_zero, Nat.mul_add, Nat.mul_one, integral_sin_pow]
  simp [Real.sin_two_pi]

theorem besselMoment_zero_pos (n : ℕ) : 0 < besselMoment n 0 := by
  induction n with
  | zero =>
    rw [besselMoment_zero]
    simp
    positivity
  | succ n ih =>
    rw [besselMoment_zero_succ]
    positivity

private def besselMomentD (n : ℕ) (x t : ℝ) : ℝ :=
  Real.sin t ^ (2 * n) * Real.cos t * Real.sin (x * Real.cos t)

private theorem besselMomentD_abs_le (n : ℕ) (x t : ℝ) : |besselMomentD n x t| ≤ 1 := by
  simp only [besselMomentD, abs_mul, abs_pow]
  have h₁ := pow_le_one₀ (abs_nonneg (Real.sin t)) (Real.abs_sin_le_one t) (n := 2 * n)
  have h₂ := mul_le_one₀ h₁ (abs_nonneg _) (Real.abs_cos_le_one t)
  exact mul_le_one₀ h₂ (abs_nonneg _) (Real.abs_sin_le_one _)

private theorem besselMoment_integral_ibp (n : ℕ) (x : ℝ) :
    (∫ t in (0 : ℝ)..2 * π, besselMomentD n x t) =
      x / (2 * n + 1) * besselMoment (n + 1) x := by
  let F := fun t => (2 * (n : ℝ) + 1) * besselMomentD n x t
  let G := fun t => x * (Real.sin t ^ (2 * (n + 1)) * Real.cos (x * Real.cos t))
  have hF : Continuous F := by unfold F besselMomentD; fun_prop
  have hG : Continuous G := by unfold G; fun_prop
  have hd (t : ℝ) :
      HasDerivAt (fun u => Real.sin u ^ (2 * n + 1) * Real.sin (x * Real.cos u))
        (F t - G t) t := by
    refine (((Real.hasDerivAt_sin t).pow (2 * n + 1)).mul
      (((Real.hasDerivAt_cos t).const_mul x).sin)).congr_deriv ?_
    unfold F G besselMomentD
    rw [Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one]
    push_cast
    simp only [Pi.pow_apply, pow_succ]
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := 2 * π) (f' := fun t => F t - G t)
    (fun t _ => hd t) ((hF.sub hG).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (hF.intervalIntegrable _ _) (hG.intervalIntegrable _ _)] at hi
  unfold F G at hi
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    Real.sin_two_pi, Real.sin_zero, zero_pow (by omega : 2 * n + 1 ≠ 0),
    zero_mul, zero_mul, sub_zero] at hi
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity : 2 * (n : ℝ) + 1 ≠ 0)]
  unfold besselMoment
  exact (mul_comm _ _).trans (sub_eq_zero.mp hi)

theorem hasDerivAt_besselMoment (n : ℕ) (x : ℝ) :
    HasDerivAt (besselMoment n) (-(x / (2 * n + 1) * besselMoment (n + 1) x)) x := by
  let F := fun u t => Real.sin t ^ (2 * n) * Real.cos (u * Real.cos t)
  let G := fun u t => -besselMomentD n u t
  have hF (u : ℝ) : Continuous (F u) := by unfold F; fun_prop
  have hG (u : ℝ) : Continuous (G u) := by unfold G besselMomentD; fun_prop
  have hd (u t : ℝ) : HasDerivAt (fun y => F y t) (G u t) u := by
    refine ((((hasDerivAt_id' u).mul_const (Real.cos t)).cos).const_mul
      (Real.sin t ^ (2 * n))).congr_deriv ?_
    unfold G besselMomentD
    ring
  rw [← besselMoment_integral_ibp, ← intervalIntegral.integral_neg]
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (bound := fun _ => (1 : ℝ)) (s := Set.univ)
    (Filter.univ_mem : Set.univ ∈ 𝓝 x)
    (.of_forall fun u => (hF u).aestronglyMeasurable)
    ((hF x).intervalIntegrable _ _) (hG x).aestronglyMeasurable
    (.of_forall fun t _ u _ => by
      rw [Real.norm_eq_abs, show G u t = -besselMomentD n u t from rfl, abs_neg]
      exact besselMomentD_abs_le n u t)
    (continuous_const.intervalIntegrable _ _) (.of_forall fun t _ u _ => hd u t)).2

def besselShape (n : ℕ) (x : ℝ) : ℝ := besselMoment n x / besselMoment n 0

theorem besselShape_zero (n : ℕ) : besselShape n 0 = 1 :=
  div_self (besselMoment_zero_pos n).ne'

theorem hasDerivAt_besselShape (n : ℕ) (x : ℝ) :
    HasDerivAt (besselShape n) (-(x / (2 * (n + 1)) * besselShape (n + 1) x)) x := by
  refine ((hasDerivAt_besselMoment n x).div_const (besselMoment n 0)).congr_deriv ?_
  unfold besselShape
  rw [besselMoment_zero_succ]
  have h := besselMoment_zero_pos n
  field_simp

def besselLeading (n : ℕ) (x : ℝ) : ℝ := (x / 2) ^ n / (n.factorial : ℝ)

theorem besselLeading_succ (n : ℕ) (x : ℝ) :
    besselLeading (n + 1) x = x / (2 * ((n : ℝ) + 1)) * besselLeading n x := by
  unfold besselLeading
  rw [pow_succ, Nat.factorial_succ]
  push_cast
  field_simp

theorem hasDerivAt_besselLeading (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (besselLeading n) ((n : ℝ) / x * besselLeading n x) x := by
  refine ((((hasDerivAt_id' x).div_const 2).pow n).div_const (n.factorial : ℝ)).congr_deriv ?_
  unfold besselLeading
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.add_sub_cancel, pow_succ]
    field_simp

def besselJ (n : ℕ) (x : ℝ) : ℝ := besselLeading n x * besselShape n x

theorem continuous_besselJ (n : ℕ) : Continuous (besselJ n) := by
  have h₁ : Continuous (besselLeading n) := by unfold besselLeading; fun_prop
  have h₂ : Continuous (besselShape n) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_besselShape n x).continuousAt
  exact h₁.mul h₂

theorem hasDerivAt_besselJ (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (besselJ n) ((n : ℝ) / x * besselJ n x - besselJ (n + 1) x) x := by
  refine ((hasDerivAt_besselLeading n hx).mul (hasDerivAt_besselShape n x)).congr_deriv ?_
  unfold besselJ
  rw [besselLeading_succ]
  ring

theorem deriv_besselJ (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    deriv (besselJ n) x = (n : ℝ) / x * besselJ n x - besselJ (n + 1) x :=
  (hasDerivAt_besselJ n hx).deriv

theorem besselJ_zero_eq : besselJ 0 = besselJ0 := by
  funext x
  simp [besselJ, besselLeading, besselShape, besselMoment, besselJ0]

theorem besselJ_one_eq : besselJ 1 = besselJ1 := by
  funext x
  by_cases hx : x = 0
  · simp [hx, besselJ, besselLeading, besselJ1_zero]
  have h := deriv_besselJ 0 hx
  rw [besselJ_zero_eq, deriv_besselJ0] at h
  simpa using h.symm

private theorem besselJ_rec_of_lower (n : ℕ) {x : ℝ} (hx : x ≠ 0)
    (h : HasDerivAt (besselJ (n + 1)) (besselJ n x -
      ((n : ℝ) + 1) / x * besselJ (n + 1) x) x) :
    besselJ (n + 2) x = (2 * ((n : ℝ) + 1) / x) * besselJ (n + 1) x - besselJ n x := by
  have hh := (hasDerivAt_besselJ (n + 1) hx).unique h
  push_cast at hh
  rw [mul_div_assoc, mul_assoc]
  linarith only [hh]

theorem hasDerivAt_besselJ_succ (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (besselJ (n + 1)) (besselJ n x -
      ((n : ℝ) + 1) / x * besselJ (n + 1) x) x := by
  induction n generalizing x with
  | zero =>
    simpa only [Nat.zero_add, Nat.cast_zero, zero_add, besselJ_zero_eq, besselJ_one_eq,
      one_div, inv_mul_eq_div] using hasDerivAt_besselJ1 hx
  | succ n ih =>
    have he : besselJ (n + 2) =ᶠ[𝓝 x] (fun y =>
        (2 * ((n : ℝ) + 1) / y) * besselJ (n + 1) y - besselJ n y) := by
      filter_upwards [eventually_ne_nhds hx] with y hy
      exact besselJ_rec_of_lower n hy (ih hy)
    have hd := ((((hasDerivAt_const x (2 * ((n : ℝ) + 1))).fun_div (hasDerivAt_id' x) hx).mul
      (ih hx)).sub (hasDerivAt_besselJ n hx)).congr_of_eventuallyEq he
    refine hd.congr_deriv ?_
    change _ = besselJ (n + 1) x - (((n + 1 : ℕ) : ℝ) + 1) / x * besselJ (n + 2) x
    rw [he.eq_of_nhds]
    push_cast
    field_simp
    ring

theorem besselJ_rec (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    besselJ (n + 2) x = (2 * ((n : ℝ) + 1) / x) * besselJ (n + 1) x - besselJ n x :=
  besselJ_rec_of_lower n hx (hasDerivAt_besselJ_succ n hx)

theorem besselJ_ode (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    deriv (deriv (besselJ n)) x + deriv (besselJ n) x / x +
      (1 - (n : ℝ) ^ 2 / x ^ 2) * besselJ n x = 0 := by
  have he : deriv (besselJ n) =ᶠ[𝓝 x] (fun y =>
      (n : ℝ) / y * besselJ n y - besselJ (n + 1) y) := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact deriv_besselJ n hy
  have hd := ((((hasDerivAt_const x (n : ℝ)).fun_div (hasDerivAt_id' x) hx).mul
    (hasDerivAt_besselJ n hx)).sub (hasDerivAt_besselJ_succ n hx)).congr_of_eventuallyEq he
  rw [hd.deriv, deriv_besselJ n hx]
  field_simp
  ring

end FPW
