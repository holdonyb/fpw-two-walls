import FPW.Prelude
import FPW.ModeBanach
import FPW.StripAlgebra
import FPW.ShapeGeometry
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Calculus.TangentCone.Real

noncomputable section

namespace FPW.WarpCylinder

open Filter Set Metric ComplexConjugate
open scoped Topology NNReal

/-- Universal cover of the closed cylinder. The physical application takes T = 2L. -/
def strip (T : ℝ) : Set ℂ := {z | z.re ∈ Icc 0 T}

def openStrip (T : ℝ) : Set ℂ := {z | z.re ∈ Ioo 0 T}

variable {T : ℝ} {s k : ℕ} {g : ℤ → ℂ} {z w : ℂ}

theorem convex_strip (T : ℝ) : Convex ℝ (strip T) :=
  (convex_Icc (0 : ℝ) T).linear_preimage Complex.reCLM.toLinearMap

theorem isOpen_openStrip (T : ℝ) : IsOpen (openStrip T) :=
  isOpen_Ioo.preimage Complex.continuous_re

theorem openStrip_subset (T : ℝ) : openStrip T ⊆ strip T :=
  fun _ hz => Ioo_subset_Icc_self hz

theorem uniqueDiffOn_strip (hT : 0 < T) : UniqueDiffOn ℂ (strip T) := by
  have h : (interior (strip T)).Nonempty := by
    obtain ⟨t, ht, ht'⟩ := exists_between hT
    refine ⟨(t : ℂ), interior_maximal (openStrip_subset T) (isOpen_openStrip T) ?_⟩
    exact ⟨ht, ht'⟩
  exact (uniqueDiffOn_convex (convex_strip T) h).mono_field

/-- A summable majorant independent of height and angle. -/
def decay (n : ℤ) : ℝ := 1 / stripBracket n ^ 2

theorem decay_summable : Summable decay := by
  have h : Summable (fun n : ℤ => 1 / (n : ℝ)^2) :=
    Real.summable_one_div_int_pow.mpr (by norm_num)
  have hu : Summable (fun n : ℤ => if n = 0 then (1 : ℝ) else 0) :=
    (hasSum_ite_eq 0 (1 : ℝ)).summable
  refine Summable.of_nonneg_of_le (fun n => by unfold decay; positivity) ?_ (h.add hu)
  intro n
  rw [decay, stripBracket_sq]
  by_cases hn : n = 0
  · simp [hn]
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    simp only [hn, if_false, add_zero]
    exact one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_left zero_le_one)

def height (T : ℝ) (n : ℤ) : ℝ := Real.sqrt (1 + Real.exp ((n : ℝ) * T) ^ 2)

def budget (T : ℝ) (s : ℕ) (g : ℤ → ℂ) : ℝ :=
  shapeSize T s g * ∑' n, decay n

theorem height_ge_one (T : ℝ) (n : ℤ) : 1 ≤ height T n :=
  Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (Real.exp ((n : ℝ) * T))])

theorem height_ge_exp (T : ℝ) (n : ℤ) : Real.exp ((n : ℝ) * T) ≤ height T n :=
  Real.le_sqrt_of_sq_le (by linarith)

theorem height_bound (hz : z ∈ strip T) (n : ℤ) :
    ‖Complex.exp ((n : ℂ) * z)‖ ≤ height T n := by
  simp only [Complex.norm_exp, Complex.mul_re, Complex.intCast_re,
    Complex.intCast_im, zero_mul, sub_zero]
  rcases le_total 0 (n : ℝ) with h | h
  · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz.2 h)).trans (height_ge_exp T n)
  · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg h hz.1)).trans
      (height_ge_one T n)

theorem budget_nonneg (T : ℝ) (s : ℕ) (g : ℤ → ℂ) : 0 ≤ budget T s g :=
  mul_nonneg (Real.sqrt_nonneg _) (tsum_nonneg fun _ => by unfold decay; positivity)

private theorem shape_coeff_bound (hg : shapeData T s g) (n : ℤ) :
    shapeWeight T s n * ‖g n‖ ≤ shapeSize T s g :=
  Real.le_sqrt_of_sq_le (Summable.le_tsum hg n (fun _ _ => sq_nonneg _))

theorem coefficient_majorant (hg : shapeData T s g) (hs : 4 ≤ s)
    (hk : k ≤ 2) (n : ℤ) :
    |(n : ℝ)| ^ k * ‖g n‖ * height T n ≤ shapeSize T s g * decay n := by
  have hh := stripBracket_pos' n
  have hne : |(n : ℝ)| ≤ stripBracket n := by
    nlinarith [stripBracket_sq n, sq_abs (n : ℝ), abs_nonneg (n : ℝ)]
  have hpow : |(n : ℝ)| ^ k * stripBracket n ^ 2 ≤ stripBracket n ^ s := by
    calc
      _ ≤ stripBracket n ^ k * stripBracket n ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hne k) (sq_nonneg _)
      _ = stripBracket n ^ (k+2) := (pow_add ..).symm
      _ ≤ _ := pow_le_pow_right₀ (stripBracket_one_le n) (by omega)
  rw [decay, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
  calc
    _ = (|(n : ℝ)| ^ k * stripBracket n ^ 2) * height T n * ‖g n‖ := by ring
    _ ≤ shapeWeight T s n * ‖g n‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hpow (Real.sqrt_nonneg _)) (norm_nonneg _)
    _ ≤ _ := shape_coeff_bound hg n

def mode (g : ℤ → ℂ) (k : ℕ) (n : ℤ) (z : ℂ) : ℂ :=
  (n : ℂ)^k * g n * Complex.exp ((n : ℂ) * z)

/-- The kth complex derivative of the unshifted Laurent series. -/
def jet (g : ℤ → ℂ) (k : ℕ) (z : ℂ) : ℂ := ∑' n, mode g k n z

theorem mode_deriv (g : ℤ → ℂ) (k : ℕ) (n : ℤ) (z : ℂ) :
    HasDerivAt (mode g k n) (mode g (k+1) n z) z := by
  convert! (((hasDerivAt_id' z).const_mul (n : ℂ)).cexp.const_mul
    ((n : ℂ)^k * g n)) using 1
  unfold mode
  ring

theorem mode_bound (hg : shapeData T s g) (hs : 4 ≤ s) (hk : k ≤ 2)
    (n : ℤ) (hz : z ∈ strip T) :
    ‖mode g k n z‖ ≤ shapeSize T s g * decay n := by
  rw [mode, norm_mul, norm_mul, norm_pow, Complex.norm_intCast]
  exact (mul_le_mul_of_nonneg_left (height_bound hz n) (by positivity)).trans
    (coefficient_majorant hg hs hk n)

theorem mode_summable (hg : shapeData T s g) (hs : 4 ≤ s) (hk : k ≤ 2)
    (hz : z ∈ strip T) : Summable (fun n => mode g k n z) :=
  Summable.of_norm_bounded (decay_summable.mul_left (shapeSize T s g))
    (fun n => mode_bound hg hs hk n hz)

theorem jet_bound (hg : shapeData T s g) (hs : 4 ≤ s) (hk : k ≤ 2) (hz : z ∈ strip T) :
    ‖jet g k z‖ ≤ budget T s g := by
  have hsum := (mode_summable hg hs hk hz).norm
  refine (norm_tsum_le_tsum_norm hsum).trans ?_
  rw [budget, ← tsum_mul_left]
  exact hsum.tsum_le_tsum (fun n => mode_bound hg hs hk n hz)
    (decay_summable.mul_left (shapeSize T s g))

theorem jet_continuousOn (hg : shapeData T s g) (hs : 4 ≤ s) (hk : k ≤ 2) :
    ContinuousOn (jet g k) (strip T) := by
  exact continuousOn_tsum (f := mode g k)
    (fun n z _ => (mode_deriv g k n z).continuousAt.continuousWithinAt)
    (decay_summable.mul_left (shapeSize T s g))
    (fun n _ hz => mode_bound hg hs hk n hz)

/-- On a closed strip the same derivative holds at the two end circles,
using slopes from within the strip. -/
theorem jet_hasDerivWithinAt (hg : shapeData T s g) (hs : 4 ≤ s)
    (hk : k+1 ≤ 2) (hz : z ∈ strip T) :
    HasDerivWithinAt (jet g k) (jet g (k+1) z) (strip T) z := by
  let B := fun n => shapeSize T s g * decay n
  have hB : Summable B := decay_summable.mul_left _
  have hle (n : ℤ) {y : ℂ} (hy : y ∈ strip T) (hne : y ≠ z) :
      ‖slope (mode g k n) z y‖ ≤ B n := by
    have h := (convex_strip T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (mode_deriv g k n x).hasDerivWithinAt)
      (fun _ hx => mode_bound hg hs hk n hx) hz hy
    rw [slope_def_module, norm_smul, norm_inv, inv_mul_le_iff₀
      (norm_pos_iff.mpr (sub_ne_zero.mpr hne)), mul_comm]
    exact h
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have ht := tendsto_tsum_of_dominated_convergence
    (𝓕 := 𝓝[strip T \ {z}] z) (f := fun y n => slope (mode g k n) z y)
    (g := fun n => mode g (k+1) n z) hB
    (fun n => hasDerivWithinAt_iff_tendsto_slope.mp (mode_deriv g k n z).hasDerivWithinAt)
    (by
      filter_upwards [self_mem_nhdsWithin] with y hy n
      exact hle n hy.1 hy.2)
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  simp only [slope_def_module, smul_eq_mul, tsum_mul_left]
  rw [(mode_summable hg hs (by omega : k ≤ 2) hy.1).tsum_sub
    (mode_summable hg hs (by omega : k ≤ 2) hz)]
  rfl

theorem jet_C2 (hT : 0 < T) (hg : shapeData T s g) (hs : 4 ≤ s) :
    ContDiffOn ℂ 2 (jet g 0) (strip T) := by
  have hu := uniqueDiffOn_strip hT
  have h0 : ∀ z ∈ strip T, HasDerivWithinAt (jet g 0) (jet g 1 z) (strip T) z :=
    fun _ hz => jet_hasDerivWithinAt hg hs (by decide) hz
  have h1 : ∀ z ∈ strip T, HasDerivWithinAt (jet g 1) (jet g 2 z) (strip T) z :=
    fun _ hz => jet_hasDerivWithinAt hg hs (by decide) hz
  have h1c : ContDiffOn ℂ 1 (jet g 1) (strip T) := by
    refine (contDiffOn_one_iff_derivWithin hu).mpr ⟨fun z hz =>
      (h1 z hz).differentiableWithinAt, ?_⟩
    exact (jet_continuousOn hg hs (by decide : 2 ≤ 2)).congr
      (fun z hz => (h1 z hz).derivWithin (hu z hz))
  refine (contDiffOn_succ_iff_derivWithin (n := 1) hu).mpr
    ⟨fun z hz => (h0 z hz).differentiableWithinAt, by simp, ?_⟩
  exact h1c.congr (fun z hz => (h0 z hz).derivWithin (hu z hz))

/-- The physical chart and the first two complex derivatives. -/
def P (a : ℝ) (g : ℤ → ℂ) (z : ℂ) : ℂ :=
  (a : ℂ) * Complex.exp z * (1 + jet g 0 z)

def P₁ (a : ℝ) (g : ℤ → ℂ) (z : ℂ) : ℂ :=
  (a : ℂ) * Complex.exp z * (1 + jet g 0 z + jet g 1 z)

def P₂ (a : ℝ) (g : ℤ → ℂ) (z : ℂ) : ℂ :=
  (a : ℂ) * Complex.exp z * (1 + jet g 0 z + 2 * jet g 1 z + jet g 2 z)

theorem P_hasDerivWithinAt (a : ℝ) (hg : shapeData T s g) (hs : 4 ≤ s)
    (hz : z ∈ strip T) : HasDerivWithinAt (P a g) (P₁ a g z) (strip T) z := by
  have h₀ := jet_hasDerivWithinAt hg hs (k := 0) (by decide) hz
  have he := ((Complex.hasDerivAt_exp z).const_mul (a : ℂ)).hasDerivWithinAt (s := strip T)
  convert! he.mul (h₀.const_add (1 : ℂ)) using 1
  unfold P₁
  ring

theorem P₁_hasDerivWithinAt (a : ℝ) (hg : shapeData T s g) (hs : 4 ≤ s)
    (hz : z ∈ strip T) : HasDerivWithinAt (P₁ a g) (P₂ a g z) (strip T) z := by
  have h₀ := jet_hasDerivWithinAt hg hs (k := 0) (by decide) hz
  have h₁ := jet_hasDerivWithinAt hg hs (k := 1) (by decide) hz
  have he := ((Complex.hasDerivAt_exp z).const_mul (a : ℂ)).hasDerivWithinAt (s := strip T)
  convert! he.mul ((h₀.const_add (1 : ℂ)).add h₁) using 1
  simp only [P₂, Pi.add_apply]
  ring

theorem P_C2 (a : ℝ) (hT : 0 < T) (hg : shapeData T s g) (hs : 4 ≤ s) :
    ContDiffOn ℝ 2 (P a g) (strip T) := by
  have h : ContDiffOn ℂ 2 (P a g) (strip T) :=
    (contDiffOn_const.mul Complex.contDiff_exp.contDiffOn).mul
      (contDiffOn_const.add (jet_C2 hT hg hs))
  exact h.restrict_scalars ℝ

theorem P_analytic (a : ℝ) (hg : shapeData T s g) (hs : 4 ≤ s) :
    AnalyticOnNhd ℂ (P a g) (openStrip T) := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_openStrip T)
  intro z hz
  exact ((P_hasDerivWithinAt a hg hs (openStrip_subset T hz)).mono
    (openStrip_subset T)).differentiableWithinAt

theorem P_hasDerivAt (a : ℝ) (hg : shapeData T s g) (hs : 4 ≤ s)
    (hz : z ∈ openStrip T) : HasDerivAt (P a g) (P₁ a g z) z :=
  (P_hasDerivWithinAt a hg hs (openStrip_subset T hz)).hasDerivAt
    (mem_of_superset ((isOpen_openStrip T).mem_nhds hz) (openStrip_subset T))

theorem P₁_hasDerivAt (a : ℝ) (hg : shapeData T s g) (hs : 4 ≤ s)
    (hz : z ∈ openStrip T) : HasDerivAt (P₁ a g) (P₂ a g z) z :=
  (P₁_hasDerivWithinAt a hg hs (openStrip_subset T hz)).hasDerivAt
    (mem_of_superset ((isOpen_openStrip T).mem_nhds hz) (openStrip_subset T))

theorem exp_split (n : ℤ) (z : ℂ) :
    (Real.exp ((n : ℝ) * z.re) : ℂ) * wallPhase z.im ^ n =
      Complex.exp ((n : ℂ) * z) := by
  rw [wallPhase, ← Complex.exp_int_mul, Complex.ofReal_exp, ← Complex.exp_add,
    Complex.ofReal_mul, Complex.ofReal_intCast, ← mul_add, Complex.re_add_im]

theorem P₁_mode (a : ℝ) (g : ℤ → ℂ) (m : ℤ) (z : ℂ) :
    stripPprime a g (m+1) z.re * wallPhase z.im ^ (m+1) =
      (a : ℂ) * Complex.exp z *
      ((if m = 0 then 1 else 0) + (mode g 0 m z + mode g 1 m z)) := by
  rw [stripPprime, stripLaurentD, add_sub_cancel_right, Complex.real_smul,
    Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_intCast]
  rw [mul_right_comm _ _ (wallPhase z.im ^ (m+1)),
    mul_assoc _ _ (wallPhase z.im ^ (m+1)), exp_split]
  push_cast
  rw [add_mul, one_mul, Complex.exp_add]
  by_cases hm : m = 0
  · simp [hm, mode]
  · simp only [hm, if_false, zero_add, mode, pow_zero, pow_one]
    ring

/-- Exact signed Fourier coefficients of the physical derivative on every
circle, including both endpoints. The constant term of 1+g contributes at n=1. -/
theorem P₁_fourier (a : ℝ) (hg : shapeData T s g) (hs : 4 ≤ s)
    (hz : z ∈ strip T) :
    HasSum (fun n : ℤ => stripPprime a g n z.re * wallPhase z.im ^ n) (P₁ a g z) := by
  let d : ℤ → ℂ := fun n => if n = 0 then 1 else 0
  have hd : HasSum d 1 := hasSum_ite_eq (0 : ℤ) (1 : ℂ)
  have h₀ : HasSum (fun n => mode g 0 n z) (jet g 0 z) :=
    (mode_summable hg hs (by decide : 0 ≤ 2) hz).hasSum
  have h₁ : HasSum (fun n => mode g 1 n z) (jet g 1 z) :=
    (mode_summable hg hs (by decide : 1 ≤ 2) hz).hasSum
  apply (Equiv.addRight (1 : ℤ)).hasSum_iff.mp
  simp only [Function.comp_def, Equiv.coe_addRight, P₁_mode, P₁, add_assoc]
  exact (hd.add (h₀.add h₁)).mul_left ((a : ℂ) * Complex.exp z)

/-- Smallness with room for comparing two distinct radii. -/
def Small (T : ℝ) (s : ℕ) (g : ℤ → ℂ) : Prop :=
  (1 + Real.exp T) * budget T s g < 1

theorem P₁_ne_zero {a : ℝ} (ha : 0 < a) (hg : shapeData T s g) (hs : 4 ≤ s)
    (hsmall : Small T s g) (hz : z ∈ strip T) : P₁ a g z ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne')
    (Complex.exp_ne_zero _)) ?_
  have hT : 1 ≤ Real.exp T := Real.one_le_exp_iff.mpr (hz.1.trans hz.2)
  have he : 2 * budget T s g < 1 :=
    (mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ 1 + Real.exp T)
      (budget_nonneg T s g)).trans_lt hsmall
  have hu := (norm_add_le _ _).trans (add_le_add
    (jet_bound hg hs (by decide : 0 ≤ 2) hz) (jet_bound hg hs (by decide : 1 ≤ 2) hz))
  rw [add_assoc]
  intro h
  have ht : jet g 0 z + jet g 1 z = -1 := eq_neg_of_add_eq_zero_right h
  rw [ht, norm_neg, norm_one] at hu
  linarith

/-! Uniform secant bounds in the physical annulus. These estimates use the
chordal distance of the two exponential images, including across the seam. -/

private theorem pow_lip {R : ℝ} (hR : 1 ≤ R) (hz : ‖z‖ ≤ R)
    (hw : ‖w‖ ≤ R) (m : ℕ) :
    ‖z^m - w^m‖ ≤ (m : ℝ) * R^m * ‖z-w‖ := by
  have hR0 := zero_le_one.trans hR
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, show z^m * z - w^m * w =
      (z^m-w^m) * z + w^m * (z-w) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul _ (z-w), norm_pow w]
    calc
      _ ≤ (m : ℝ) * R^m * ‖z-w‖ * R + R^(m+1) * ‖z-w‖ :=
        add_le_add (mul_le_mul ih hz (norm_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) hw m).trans
            (pow_le_pow_right₀ hR (Nat.le_succ _))) (norm_nonneg _))
      _ = _ := by rw [Nat.cast_succ, pow_succ]; ring

private theorem zpow_lip {x y : ℂ} (hx : 1 ≤ ‖x‖) (hy : 1 ≤ ‖y‖)
    (hx' : ‖x‖ ≤ Real.exp T) (hy' : ‖y‖ ≤ Real.exp T) (n : ℤ) :
    ‖x ^ n - y ^ n‖ ≤ |(n : ℝ)| * height T n * ‖x-y‖ := by
  cases n with
  | ofNat m =>
    change ‖x ^ (m : ℤ) - y ^ (m : ℤ)‖ ≤ |((m : ℤ) : ℝ)| * height T m * ‖x-y‖
    rw [zpow_natCast, zpow_natCast, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    have he := height_ge_exp T (m : ℤ)
    rw [Int.cast_natCast, Real.exp_nat_mul] at he
    exact (pow_lip (hx.trans hx') hx' hy' m).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
        (norm_nonneg _))
  | negSucc m =>
    have hix : ‖x⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hx
    have hiy : ‖y⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hy
    have hinv : ‖x⁻¹-y⁻¹‖ ≤ ‖x-y‖ := by
      rw [inv_sub_inv' (norm_pos_iff.mp (zero_lt_one.trans_le hx))
        (norm_pos_iff.mp (zero_lt_one.trans_le hy)), norm_mul, norm_mul, norm_sub_rev y]
      exact (mul_le_of_le_one_right (by positivity) hiy).trans
        (mul_le_of_le_one_left (norm_nonneg _) hix)
    change ‖x ^ (-((m+1 : ℕ) : ℤ)) - y ^ (-((m+1 : ℕ) : ℤ))‖ ≤
      |((-((m+1 : ℕ) : ℤ) : ℤ) : ℝ)| * height T _ * ‖x-y‖
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow, ← inv_pow,
      Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    refine (pow_lip le_rfl hix hiy (m+1)).trans ?_
    rw [one_pow]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (height_ge_one T _) (Nat.cast_nonneg _))
      hinv (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))

theorem jet_secant (hg : shapeData T s g) (hs : 4 ≤ s)
    (hz : z ∈ strip T) (hw : w ∈ strip T) :
    ‖jet g 0 z - jet g 0 w‖ ≤ budget T s g * ‖Complex.exp z - Complex.exp w‖ := by
  have sz := mode_summable hg hs (by decide : 0 ≤ 2) hz
  have sw := mode_summable hg hs (by decide : 0 ≤ 2) hw
  unfold jet
  rw [← sz.tsum_sub sw, budget, ← tsum_mul_left, ← tsum_mul_right]
  refine (norm_tsum_le_tsum_norm (sz.sub sw).norm).trans
    ((sz.sub sw).norm.tsum_le_tsum ?_
      ((decay_summable.mul_left _).mul_right _))
  intro n
  have hp := zpow_lip (T := T) (x := Complex.exp z) (y := Complex.exp w)
    (by rw [Complex.norm_exp]; exact Real.one_le_exp_iff.mpr hz.1)
    (by rw [Complex.norm_exp]; exact Real.one_le_exp_iff.mpr hw.1)
    (by rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr hz.2)
    (by rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr hw.2) n
  simp only [mode, pow_zero, one_mul, Complex.exp_int_mul, ← mul_sub, norm_mul]
  refine (mul_le_mul_of_nonneg_left hp (norm_nonneg (g n))).trans ?_
  have hc := coefficient_majorant hg hs (by decide : 1 ≤ 2) n
  rw [pow_one] at hc
  calc
    _ = |(n : ℝ)| * ‖g n‖ * height T n * ‖Complex.exp z - Complex.exp w‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)

theorem perturbation_secant (hg : shapeData T s g) (hs : 4 ≤ s)
    (hz : z ∈ strip T) (hw : w ∈ strip T) :
    ‖Complex.exp z * jet g 0 z - Complex.exp w * jet g 0 w‖ ≤
      (1 + Real.exp T) * budget T s g * ‖Complex.exp z - Complex.exp w‖ := by
  rw [show Complex.exp z * jet g 0 z - Complex.exp w * jet g 0 w =
    (Complex.exp z - Complex.exp w) * jet g 0 z +
    Complex.exp w * (jet g 0 z - jet g 0 w) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul (Complex.exp w)]
  have hw' : ‖Complex.exp w‖ ≤ Real.exp T := by
    rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr hw.2
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (jet_bound hg hs (by decide : 0 ≤ 2) hz) (norm_nonneg _))
    (mul_le_mul hw' (jet_secant hg hs hz hw) (norm_nonneg _) (Real.exp_pos _).le)).trans ?_
  exact le_of_eq (by ring)


theorem P_secant_lower {a : ℝ} (ha : 0 < a) (hg : shapeData T s g) (hs : 4 ≤ s)
    (hz : z ∈ strip T) (hw : w ∈ strip T) :
    a * (1 - (1 + Real.exp T) * budget T s g) * ‖Complex.exp z - Complex.exp w‖ ≤
      ‖P a g z - P a g w‖ := by
  let q := Complex.exp z * jet g 0 z - Complex.exp w * jet g 0 w
  let d := Complex.exp z - Complex.exp w
  have he : P a g z - P a g w = (a : ℂ) * (d + q) := by unfold P d q; ring
  rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ ha.le
  have ht := norm_sub_le (d + q) q
  rw [add_sub_cancel_right] at ht
  have hq : ‖q‖ ≤ (1 + Real.exp T) * budget T s g * ‖d‖ :=
    perturbation_secant hg hs hz hw
  change (1 - (1 + Real.exp T) * budget T s g) * ‖d‖ ≤ ‖d + q‖
  linarith

theorem P_eq_of_exp_eq (a : ℝ) (g : ℤ → ℂ) (h : Complex.exp z = Complex.exp w) :
    P a g z = P a g w := by
  simp only [P, jet, mode, Complex.exp_int_mul, h]

theorem P_eq_iff_exp_eq {a : ℝ} (ha : 0 < a) (hg : shapeData T s g) (hs : 4 ≤ s)
    (hsmall : Small T s g) (hz : z ∈ strip T) (hw : w ∈ strip T) :
    P a g z = P a g w ↔ Complex.exp z = Complex.exp w := by
  refine ⟨fun h => ?_, P_eq_of_exp_eq a g⟩
  have hle := P_secant_lower ha hg hs hz hw
  rw [h, sub_self, norm_zero] at hle
  by_contra hne
  exact (not_lt_of_ge hle) (mul_pos (mul_pos ha (sub_pos.mpr hsmall))
    (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))

/-- The period lattice accounts for all and only coincidences. -/
theorem P_eq_iff {a : ℝ} (ha : 0 < a) (hg : shapeData T s g) (hs : 4 ≤ s)
    (hsmall : Small T s g) (hz : z ∈ strip T) (hw : w ∈ strip T) :
    P a g z = P a g w ↔ ∃ n : ℤ, z = w + n * (2 * Real.pi * Complex.I) :=
  (P_eq_iff_exp_eq ha hg hs hsmall hz hw).trans Complex.exp_eq_exp_iff_exists_int

abbrev Cylinder (T : ℝ) := Icc (0 : ℝ) T × Circle

def point (p : Cylinder T) : ℂ := (Real.exp (p.1 : ℝ) : ℂ) * (p.2 : ℂ)

/-- No continuity is needed of the choice of argument. -/
def lift (p : Cylinder T) : ℂ := ((p.1 : ℝ) : ℂ) + ((p.2 : ℂ).arg : ℂ) * Complex.I

theorem lift_mem (p : Cylinder T) : lift p ∈ strip T := by
  change (lift p).re ∈ Icc 0 T
  rw [lift, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
  exact p.1.property

theorem exp_lift (p : Cylinder T) : Complex.exp (lift p) = point p := by
  have h := Complex.norm_mul_exp_arg_mul_I (p.2 : ℂ)
  rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h
  rw [lift, Complex.exp_add, h, point, Complex.ofReal_exp]

theorem continuous_point (T : ℝ) : Continuous (@point T) := by
  unfold point
  exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    (continuous_subtype_val.comp continuous_fst))).mul
    (continuous_subtype_val.comp continuous_snd)

theorem norm_point (p : Cylinder T) : ‖point p‖ = Real.exp (p.1 : ℝ) := by
  rw [point, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

theorem point_injective (T : ℝ) : Function.Injective (@point T) := by
  intro p q hpq
  have h := congrArg (fun x : ℂ => ‖x‖) hpq
  rw [norm_point, norm_point] at h
  have he := Real.exp_injective h
  refine Prod.ext (Subtype.ext he) (Circle.coe_injective ?_)
  unfold point at hpq
  rw [he] at hpq
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') hpq

def chart (a : ℝ) (g : ℤ → ℂ) (p : Cylinder T) : ℂ := P a g (lift p)

theorem chart_eq_P (a : ℝ) (g : ℤ → ℂ) (hz : z ∈ strip T) :
    chart a g (T := T) (⟨z.re, hz⟩, Circle.exp z.im) = P a g z := by
  apply P_eq_of_exp_eq
  rw [exp_lift, point]
  change (Real.exp z.re : ℂ) * ↑(Circle.exp z.im) = _
  rw [Circle.coe_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]

theorem chart_injective {a : ℝ} (ha : 0 < a) (hg : shapeData T s g) (hs : 4 ≤ s)
    (hsmall : Small T s g) : Function.Injective (chart a g (T := T)) := by
  intro p q h
  have he := (P_eq_iff_exp_eq ha hg hs hsmall (lift_mem p) (lift_mem q)).mp h
  rw [exp_lift, exp_lift] at he
  exact point_injective T he

theorem chart_continuous (a : ℝ) (hg : shapeData T s g) (hs : 4 ≤ s) :
    Continuous (chart a g (T := T)) := by
  have hc : Continuous (fun p : Cylinder T => jet g 0 (lift p)) := by
    apply Metric.continuous_iff.mpr
    intro p ε hε
    have hb := budget_nonneg T s g
    have hb' : 0 < 1 + budget T s g := by positivity
    obtain ⟨δ, hδ, hx⟩ := Metric.continuous_iff.mp (continuous_point T) p
      (ε / (1 + budget T s g)) (div_pos hε hb')
    refine ⟨δ, hδ, fun q hq => ?_⟩
    rw [dist_eq_norm]
    have hh := jet_secant hg hs (lift_mem q) (lift_mem p)
    rw [exp_lift, exp_lift, ← dist_eq_norm (point q) (point p)] at hh
    have hi := (lt_div_iff₀ hb').mp (hx q hq)
    rw [mul_comm] at hi
    exact hh.trans_lt ((mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) dist_nonneg).trans_lt hi)
  change Continuous (fun p : Cylinder T => P a g (lift p))
  simp only [P, exp_lift]
  exact (continuous_const.mul (continuous_point T)).mul (continuous_const.add hc)

theorem chart_embedding {a : ℝ} (ha : 0 < a) (hg : shapeData T s g) (hs : 4 ≤ s)
    (hsmall : Small T s g) : Topology.IsClosedEmbedding (chart a g (T := T)) :=
  (chart_continuous a hg hs).isClosedEmbedding (chart_injective ha hg hs hsmall)

theorem range_chart (a : ℝ) (g : ℤ → ℂ) (T : ℝ) :
    range (chart a g (T := T)) = P a g '' strip T := by
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨lift p, lift_mem p, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, chart_eq_P a g hw⟩

theorem isCompact_image (a : ℝ) (hg : shapeData T s g) (hs : 4 ≤ s) :
    IsCompact (P a g '' strip T) := by
  rw [← range_chart]
  exact isCompact_range (chart_continuous a hg hs)


/-! Decoding the actual shape parameter from the Banach space. -/

open ModeBanach ModeBlock

variable {L : ℝ}

def coeff (L : ℝ) (s : ℕ) (u : ModeBanach.Space) : ℤ → ℂ
  | .ofNat 0 => (u.1 : ℂ)
  | .ofNat (n+1) => (input L (weight s) n u).1
  | .negSucc n => (input L (weight s) n u).2

theorem coeff_zero (L : ℝ) (s : ℕ) (u : ModeBanach.Space) :
    coeff L s u 0 = (u.1 : ℂ) := rfl

theorem coeff_pos (L : ℝ) (s n : ℕ) (u : ModeBanach.Space) :
    coeff L s u ((n : ℤ)+1) = (input L (weight s) n u).1 := rfl

theorem coeff_neg (L : ℝ) (s n : ℕ) (u : ModeBanach.Space) :
    coeff L s u (-((n : ℤ)+1)) = (input L (weight s) n u).2 := rfl

theorem coeff_add (L : ℝ) (s : ℕ) (u v : ModeBanach.Space) :
    coeff L s (u+v) = coeff L s u + coeff L s v := by
  funext m
  cases m with
  | ofNat n =>
    cases n with
    | zero => exact Complex.ofReal_add _ _
    | succ n =>
      change (input L (weight s) n (u+v)).1 = _
      rw [map_add]
      rfl
  | negSucc n =>
    change (input L (weight s) n (u+v)).2 = _
    rw [map_add]
    rfl

theorem coeff_smul (L : ℝ) (s : ℕ) (r : ℝ) (u : ModeBanach.Space) :
    coeff L s (r • u) = r • coeff L s u := by
  funext m
  cases m with
  | ofNat n =>
    cases n with
    | zero =>
      change ((r * u.1 : ℝ) : ℂ) = r • (u.1 : ℂ)
      rw [Complex.ofReal_mul, Complex.real_smul]
    | succ n =>
      change (input L (weight s) n (r • u)).1 = _
      rw [map_smul]
      rfl
  | negSucc n =>
    change (input L (weight s) n (r • u)).2 = _
    rw [map_smul]
    rfl

theorem tracePair_coeff (L x : ℝ) (s n : ℕ) (u : ModeBanach.Space) :
    tracePair L x s n u =
      (Real.exp ((((n : ℤ)+1 : ℤ) : ℝ) * x) • coeff L s u ((n : ℤ)+1),
       Real.exp (((-((n : ℤ)+1) : ℤ) : ℝ) * x) • coeff L s u (-((n : ℤ)+1))) := by
  rw [tracePair_input, coeff_pos, coeff_neg]
  simp only [ModeBlock.scale, Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_one,
    Int.cast_natCast, Int.cast_neg, neg_mul, mul_neg]

private theorem tracePair_coeff_bound {x : ℝ} (hx : x ∈ Icc 0 (2 * L))
    (s n : ℕ) (u : ModeBanach.Space) :
    weight s n * ‖tracePair L x s n u‖ ≤ ‖u.2 n‖ := by
  have hp : scale (x - 2*L) (n+1) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hx.2))
  have hn : scale (-x) (n+1) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr hx.1))
  have hw := (inv_pos.mpr (weight_pos s n)).le
  rw [← le_inv_mul_iff₀ (weight_pos s n), tracePair_apply, Prod.norm_def]
  simp only [norm_smul, Complex.norm_conj, Real.norm_of_nonneg (scale_pos _ _).le,
    Real.norm_of_nonneg hw]
  exact max_le
    ((mul_le_of_le_one_left (by positivity) hp).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hw))
    ((mul_le_of_le_one_left (by positivity) hn).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hw))

private theorem sq_endpoint_bound {m : ℤ} {v : ℂ} {b : ℝ} (hT : 0 ≤ T)
    (h : ∀ x ∈ Icc 0 T, stripBracket m ^ s * ‖Real.exp ((m : ℝ) * x) • v‖ ≤ b) :
    (shapeWeight T s m * ‖v‖)^2 ≤ 2*b^2 := by
  have h0 := h 0 ⟨le_rfl, hT⟩
  have h1 := h T ⟨hT, le_rfl⟩
  rw [mul_zero, Real.exp_zero, one_smul] at h0
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
  have hb := stripBracket_pos' m
  rw [shapeWeight, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  calc
    _ = (stripBracket m ^ s * ‖v‖)^2 +
        (stripBracket m ^ s * (Real.exp ((m : ℝ) * T) * ‖v‖))^2 := by ring
    _ ≤ b^2 + b^2 := add_le_add (pow_le_pow_left₀ (by positivity) h0 _)
      (pow_le_pow_left₀ (by positivity) h1 _)
    _ = _ := (two_mul _).symm

private def cost (L : ℝ) (s : ℕ) (u : ModeBanach.Space) (m : ℤ) : ℝ :=
  (shapeWeight (2*L) s m * ‖coeff L s u m‖)^2

private theorem cost_pos (hL : 0 ≤ L) (s n : ℕ) (u : ModeBanach.Space) :
    cost L s u ((n+1 : ℕ) : ℤ) ≤ 2 * ‖u.2 n‖^2 := by
  apply sq_endpoint_bound (by positivity)
  intro x hx
  have h := tracePair_coeff_bound hx s n u
  rw [tracePair_coeff, Prod.norm_def] at h
  rw [Nat.cast_add, Nat.cast_one]
  have he : stripBracket ((n : ℤ)+1)^s = weight s n := by
    simp [stripBracket, stripFreq_eq, sq_abs, weight]
  rw [he]
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (weight_pos s n).le).trans h

private theorem cost_neg (hL : 0 ≤ L) (s n : ℕ) (u : ModeBanach.Space) :
    cost L s u (-((n : ℤ)+1)) ≤ 2 * ‖u.2 n‖^2 := by
  apply sq_endpoint_bound (by positivity)
  intro x hx
  have h := tracePair_coeff_bound hx s n u
  rw [tracePair_coeff, Prod.norm_def] at h
  have he : stripBracket (-((n : ℤ)+1))^s = weight s n := by
    simp [stripBracket, stripFreq_eq, sq_abs, weight]
    ring_nf
  rw [he]
  exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (weight_pos s n).le).trans h

private theorem cost_halves (hL : 0 ≤ L) (s : ℕ) (u : ModeBanach.Space) :
    (Summable fun n : ℕ => cost L s u n) ∧
    (Summable fun n : ℕ => cost L s u (-((n : ℤ)+1))) := by
  have hsum := (tail_iff.mp (lp.memℓp u.2)).mul_left 2
  exact ⟨(summable_nat_add_iff 1).mp
    (Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => cost_pos hL s n u) hsum),
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => cost_neg hL s n u) hsum⟩

theorem coeff_shapeData (hL : 0 ≤ L) (s : ℕ) (u : ModeBanach.Space) :
    shapeData (2*L) s (coeff L s u) :=
  Summable.of_nat_of_neg_add_one (cost_halves hL s u).1 (cost_halves hL s u).2

theorem coeff_shapeSize (hL : 0 ≤ L) (s : ℕ) (u : ModeBanach.Space) :
    shapeSize (2*L) s (coeff L s u) ≤ 3 * ‖u‖ := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  obtain ⟨hpos, hneg⟩ := cost_halves hL s u
  have hsum := (tail_iff.mp (lp.memℓp u.2)).mul_left 2
  have hp := ((summable_nat_add_iff 1).mpr hpos).tsum_le_tsum
    (fun n => cost_pos hL s n u) hsum
  have hn := hneg.tsum_le_tsum (fun n => cost_neg hL s n u) hsum
  rw [tsum_mul_left, ← tail_norm_sq] at hp hn
  have h0 : cost L s u 0 = 2 * ‖u.1‖^2 := by
    rw [cost, coeff_zero, shapeWeight, mul_pow, mul_pow,
      Real.sq_sqrt (by positivity), Complex.norm_real]
    norm_num [stripBracket, stripFreq]
  have h1 : ‖u.1‖^2 ≤ ‖u‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _
  have h2 : ‖u.2‖^2 ≤ ‖u‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _
  change ∑' n, cost L s u n ≤ _
  rw [tsum_of_nat_of_neg_add_one hpos hneg, hpos.tsum_eq_zero_add, Nat.cast_zero, h0]
  nlinarith only [hp, hn, h1, h2, sq_nonneg ‖u‖]


private theorem tsum_pairs {f : ℤ → ℂ} (hf : Summable f) :
    (∑' n, f n) = f 0 + ∑' n : ℕ, (f ((n : ℤ)+1) + f (-((n : ℤ)+1))) := by
  obtain ⟨hp, hn⟩ := summable_int_iff_summable_nat_and_neg.mp hf
  have hp' : Summable (fun n : ℕ => f ((n : ℤ)+1)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hp
  have hn' : Summable (fun n : ℕ => f (-((n : ℤ)+1))) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hn
  rw [tsum_of_nat_of_neg_add_one hp hn', hp.tsum_eq_zero_add, Nat.cast_zero,
    add_assoc, hp'.tsum_add hn']
  simp only [Nat.cast_add, Nat.cast_one]

private theorem mode_split (g : ℤ → ℂ) (n : ℤ) (z : ℂ) :
    mode g 0 n z = wallPhase z.im ^ n * (Real.exp ((n : ℝ) * z.re) • g n) := by
  rw [mode, ← exp_split n, Complex.real_smul, pow_zero]
  ring

private theorem mode_pair (L : ℝ) (s n : ℕ) (u : ModeBanach.Space) (z : ℂ) :
    mode (coeff L s u) 0 ((n : ℤ)+1) z + mode (coeff L s u) 0 (-((n : ℤ)+1)) z =
      wallPhase z.im ^ (n+1) * (tracePair L z.re s n u).1 +
      conj (wallPhase z.im ^ (n+1)) * (tracePair L z.re s n u).2 := by
  have hc : conj (wallPhase z.im) = (wallPhase z.im)⁻¹ :=
    eq_inv_of_mul_eq_one_left (wallPhase_conj_mul _)
  rw [mode_split, mode_split, tracePair_coeff, map_pow, hc, inv_pow, zpow_neg]
  have hp : wallPhase z.im ^ ((n : ℤ)+1) = wallPhase z.im ^ (n+1) := by
    rw [← zpow_natCast, Nat.cast_add, Nat.cast_one]
  rw [hp]

/-- The cylinder and the two-wall construction evaluate the same shape,
including on both endpoint circles. -/
theorem jet_coeff (u : ModeBanach.Space) (hs : 4 ≤ s) (hz : z ∈ strip (2*L)) :
    jet (coeff L s u) 0 z = ev L z.re s z.im u := by
  have hL : 0 ≤ L := by linarith [hz.1, hz.2]
  have hsum := mode_summable (coeff_shapeData hL s u) hs (by decide : 0 ≤ 2) hz
  rw [jet, tsum_pairs hsum, ev_apply hz (by omega)]
  have hzero : mode (coeff L s u) 0 0 z = (u.1 : ℂ) := by simp [mode, coeff_zero]
  simp only [hzero, mode_pair]

theorem P_recoveredWall (a : ℝ) (u : ModeBanach.Space) (hs : 4 ≤ s)
    (hz : z ∈ strip (2*L)) :
    P a (coeff L s u) z =
      recoveredWall (a * Real.exp z.re) (ev L z.re s) u z.im := by
  have he := exp_split 1 z
  rw [Int.cast_one, one_mul, Int.cast_one, one_mul, zpow_one] at he
  rw [P, jet_coeff u hs hz, ← he, recoveredWall, Complex.ofReal_mul]
  ring

def coord (x t : ℝ) : ℂ := (x : ℂ) + (t : ℂ) * Complex.I

theorem coord_re (x t : ℝ) : (coord x t).re = x := by simp [coord]
theorem coord_im (x t : ℝ) : (coord x t).im = t := by simp [coord]

theorem coord_mem {x : ℝ} (hx : x ∈ Icc 0 T) (t : ℝ) : coord x t ∈ strip T := by
  change (coord x t).re ∈ Icc 0 T
  rwa [coord_re]

theorem P_slice (a : ℝ) (u : ModeBanach.Space) (hs : 4 ≤ s) {x : ℝ}
    (hx : x ∈ Icc 0 (2*L)) (t : ℝ) :
    P a (coeff L s u) (coord x t) = recoveredWall (a * Real.exp x) (ev L x s) u t := by
  rw [P_recoveredWall a u hs (coord_mem hx t), coord_re, coord_im]

theorem P_inner (a : ℝ) (hL : 0 ≤ L) (u : ModeBanach.Space) (hs : 4 ≤ s) (t : ℝ) :
    P a (coeff L s u) (coord 0 t) = recoveredWall a (ev L 0 s) u t := by
  rw [P_slice a u hs (show (0 : ℝ) ∈ Icc 0 (2*L) from ⟨le_rfl, by positivity⟩),
    Real.exp_zero, mul_one]

theorem P_outer (a b : ℝ) (hL : 0 ≤ L) (hb : a * Real.exp L = b)
    (u : ModeBanach.Space) (hs : 4 ≤ s) (t : ℝ) :
    P a (coeff L s u) (coord L t) = recoveredWall b (ev L L s) u t := by
  rw [P_slice a u hs (show L ∈ Icc 0 (2*L) from ⟨hL, by linarith⟩), hb]

theorem eventually_small (hL : 0 ≤ L) (s : ℕ) :
    ∀ᶠ u : ModeBanach.Space in 𝓝 0, Small (2*L) s (coeff L s u) := by
  have hc : Continuous (fun u : ModeBanach.Space =>
      (1 + Real.exp (2*L)) * (3 * ‖u‖ * ∑' n, decay n)) := by fun_prop
  have ht := hc.continuousAt (x := 0) |>.eventually
    (gt_mem_nhds (show (1 + Real.exp (2*L)) *
      (3 * ‖(0 : ModeBanach.Space)‖ * ∑' n, decay n) < 1 by simp))
  filter_upwards [ht] with u hu
  have hd : 0 ≤ ∑' n, decay n := tsum_nonneg (fun _ => by unfold decay; positivity)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (coeff_shapeSize hL s u) hd)
    (by positivity : 0 ≤ 1 + Real.exp (2*L))) hu


/-! Location of the physical chart relative to the chosen ambient
homeomorphism. Only its two boundary traces are used. -/

theorem P_norm_bound {a : ℝ} (ha : 0 < a) (hg : shapeData T s g) (hs : 4 ≤ s)
    (hz : z ∈ strip T) :
    ‖P a g z‖ ≤ a * Real.exp T * (1 + budget T s g) := by
  rw [P, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg ha.le]
  refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hz.2) ha.le)
    ((norm_add_le _ _).trans ?_) (norm_nonneg _) (by positivity)
  rw [norm_one]
  exact add_le_add le_rfl (jet_bound hg hs (by decide) hz)

theorem P_slice_re_ne {a : ℝ} (ha : 0 < a) (hg : shapeData T s g) (hs : 4 ≤ s)
    (hsmall : Small T s g) {x y : ℝ} (hx : x ∈ Icc 0 T) (hy : y ∈ Icc 0 T)
    (hne : x ≠ y) (t u : ℝ) :
    P a g (coord x t) ≠ P a g (coord y u) := by
  intro he
  have h := (P_eq_iff_exp_eq ha hg hs hsmall (coord_mem hx t) (coord_mem hy u)).mp he
  have hn := congrArg (fun z : ℂ => ‖z‖) h
  rw [Complex.norm_exp, Complex.norm_exp, coord_re, coord_re] at hn
  exact hne (Real.exp_injective hn)

private theorem wall_norm (e : ℂ ≃ₜ ℂ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    ‖e.symm (shapeWall e r t)‖ = r := by
  rw [shapeWall_apply, e.symm_apply_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hr.le, wallPhase, Complex.norm_exp_ofReal_mul_I, mul_one]

private theorem wall_of_norm (e : ℂ ≃ₜ ℂ) {r : ℝ} {p : ℂ} (h : ‖e.symm p‖ = r) :
    shapeWall e r (e.symm p).arg = p := by
  rw [shapeWall_apply, ← h, wallPhase, Complex.norm_mul_exp_arg_mul_I, e.apply_symm_apply]

private theorem preimage_radius_continuous {J : Set ℝ} (hJ : J ⊆ Icc 0 T)
    (a : ℝ) (hg : shapeData T s g) (hs : 4 ≤ s) (e : ℂ ≃ₜ ℂ) (t : ℝ) :
    ContinuousOn (fun x => ‖e.symm (P a g (coord x t))‖) J := by
  have hc : ContinuousOn (P a g) (strip T) :=
    (continuousOn_const.mul Complex.continuous_exp.continuousOn).mul
      (continuousOn_const.add (jet_continuousOn hg hs (by decide : 0 ≤ 2)))
  have hd : Continuous (fun x : ℝ => coord x t) :=
    Complex.continuous_ofReal.add continuous_const
  exact (e.symm.continuous.comp_continuousOn
    (hc.comp hd.continuousOn (fun _ hx => coord_mem (hJ hx) t))).norm

/-- Starting at the marked outer wall, vary the log-radius in (0,2L].
The inverse image radius cannot cross the inner circle without identifying
two distinct radii in the injective physical cylinder. -/
theorem P_mem_exterior {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hL : 0 < L) (hb : a * Real.exp L = b) {u : ModeBanach.Space}
    (hs : 4 ≤ s) (hsmall : Small (2*L) s (coeff L s u)) {e : ℂ ≃ₜ ℂ}
    (hi : shapeWall e a = recoveredWall a (ev L 0 s) u)
    (ho : shapeWall e b = recoveredWall b (ev L L s) u)
    {x : ℝ} (hx : x ∈ Ioc 0 (2*L)) (t : ℝ) :
    P a (coeff L s u) (coord x t) ∈ exterior (shapeDomain e a) := by
  let f := fun x => ‖e.symm (P a (coeff L s u) (coord x t))‖
  have hg := coeff_shapeData hL.le s u
  have hc : ContinuousOn f (Ioc 0 (2*L)) :=
    preimage_radius_continuous Ioc_subset_Icc_self a hg hs e t
  have hfl : f L = b := by
    unfold f
    rw [P_outer a b hL.le hb u hs, ← ho, wall_norm e (ha.trans hab)]
  have hrad : a < f x := by
    by_contra! hbad
    obtain ⟨y, hy, he⟩ := isPreconnected_Ioc.intermediate_value hx
      (show L ∈ Ioc 0 (2*L) from ⟨hL, by linarith⟩) hc
      (show a ∈ Icc (f x) (f L) from ⟨hbad, hab.le.trans_eq hfl.symm⟩)
    have h := wall_of_norm e he
    rw [hi, ← P_inner a hL.le u hs] at h
    exact P_slice_re_ne ha hg hs hsmall ⟨le_rfl, by positivity⟩
      (Ioc_subset_Icc_self hy) hy.1.ne _ _ h
  change P a (coeff L s u) (coord x t) ∉ closure (shapeDomain e a)
  rw [shapeDomain_closure e ha]
  rintro ⟨p, hp, he⟩
  unfold f at hrad
  rw [← he, e.symm_apply_apply] at hrad
  rw [mem_closedBall, dist_zero_right] at hp
  exact (not_lt_of_ge hp) hrad

/-- The section between the two marked walls is inside the outer domain. -/
theorem P_mem_outer {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hL : 0 < L) (hb : a * Real.exp L = b) {u : ModeBanach.Space}
    (hs : 4 ≤ s) (hsmall : Small (2*L) s (coeff L s u)) {e : ℂ ≃ₜ ℂ}
    (hi : shapeWall e a = recoveredWall a (ev L 0 s) u)
    (ho : shapeWall e b = recoveredWall b (ev L L s) u)
    {x : ℝ} (hx : x ∈ Ico 0 L) (t : ℝ) :
    P a (coeff L s u) (coord x t) ∈ shapeDomain e b := by
  let f := fun x => ‖e.symm (P a (coeff L s u) (coord x t))‖
  have hg := coeff_shapeData hL.le s u
  have hJ : Ico 0 L ⊆ Icc 0 (2*L) :=
    fun y hy => ⟨hy.1, hy.2.le.trans (by linarith)⟩
  have hc : ContinuousOn f (Ico 0 L) := preimage_radius_continuous hJ a hg hs e t
  have hf0 : f 0 = a := by
    unfold f
    rw [P_inner a hL.le u hs, ← hi, wall_norm e ha]
  have hrad : f x < b := by
    by_contra! hbad
    obtain ⟨y, hy, he⟩ := isPreconnected_Ico.intermediate_value
      (show (0 : ℝ) ∈ Ico 0 L from ⟨le_rfl, hL⟩) hx hc
      (show b ∈ Icc (f 0) (f x) from ⟨hf0.trans_le hab.le, hbad⟩)
    have h := wall_of_norm e he
    rw [ho, ← P_outer a b hL.le hb u hs] at h
    exact P_slice_re_ne ha hg hs hsmall ⟨hL.le, by linarith⟩ (hJ hy) hy.2.ne' _ _ h
  exact ⟨_, mem_ball_zero_iff.mpr hrad, e.apply_symm_apply _⟩


/-! Physical radial and angular differentiation, including both end circles. -/

theorem coord_hasDerivAt_x (x t : ℝ) :
    HasDerivAt (fun y => coord y t) 1 x := by
  have h : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using!
      (Complex.ofRealCLM.hasDerivAt (x := x))
  exact h.add_const _

theorem coord_hasDerivAt_t (x t : ℝ) :
    HasDerivAt (coord x) Complex.I t := by
  have h : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 t := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using!
      (Complex.ofRealCLM.hasDerivAt (x := t))
  simpa only [one_mul] using! (h.mul_const Complex.I).const_add (x : ℂ)

theorem diff_x {f : ℂ → ℂ} {d : ℂ} {x t : ℝ}
    (h : HasDerivWithinAt f d (strip T) (coord x t)) :
    HasDerivWithinAt (fun y => f (coord y t)) d (Icc 0 T) x := by
  simpa only [mul_one] using! (h.comp x (coord_hasDerivAt_x x t).hasDerivWithinAt
    (s := Icc 0 T) (fun _ hy => coord_mem hy t))

theorem diff_t {f : ℂ → ℂ} {d : ℂ} {x t : ℝ} (hx : x ∈ Icc 0 T)
    (h : HasDerivWithinAt f d (strip T) (coord x t)) :
    HasDerivAt (fun y => f (coord x y)) (Complex.I * d) t :=
  h.scomp_hasDerivAt t (coord_hasDerivAt_t x t) (coord_mem hx)

theorem P_x (a : ℝ) (hg : shapeData T s g) (hs : 4 ≤ s)
    {x : ℝ} (hx : x ∈ Icc 0 T) (t : ℝ) :
    HasDerivWithinAt (fun y => P a g (coord y t)) (P₁ a g (coord x t)) (Icc 0 T) x :=
  diff_x (P_hasDerivWithinAt a hg hs (coord_mem hx t))

theorem P_t (a : ℝ) (hg : shapeData T s g) (hs : 4 ≤ s)
    {x : ℝ} (hx : x ∈ Icc 0 T) (t : ℝ) :
    HasDerivAt (fun y => P a g (coord x y)) (Complex.I * P₁ a g (coord x t)) t :=
  diff_t hx (P_hasDerivWithinAt a hg hs (coord_mem hx t))

theorem P_xx (a : ℝ) (hg : shapeData T s g) (hs : 4 ≤ s)
    {x : ℝ} (hx : x ∈ Icc 0 T) (t : ℝ) :
    HasDerivWithinAt (fun y => P₁ a g (coord y t)) (P₂ a g (coord x t)) (Icc 0 T) x :=
  diff_x (P₁_hasDerivWithinAt a hg hs (coord_mem hx t))

theorem P_xt (a : ℝ) (hg : shapeData T s g) (hs : 4 ≤ s)
    {x : ℝ} (hx : x ∈ Icc 0 T) (t : ℝ) :
    HasDerivAt (fun y => P₁ a g (coord x y)) (Complex.I * P₂ a g (coord x t)) t :=
  diff_t hx (P₁_hasDerivWithinAt a hg hs (coord_mem hx t))

theorem P_tt (a : ℝ) (hg : shapeData T s g) (hs : 4 ≤ s)
    {x : ℝ} (hx : x ∈ Icc 0 T) (t : ℝ) :
    HasDerivAt (fun y => Complex.I * P₁ a g (coord x y)) (-P₂ a g (coord x t)) t := by
  simpa only [← mul_assoc, Complex.I_mul_I, neg_one_mul] using!
    (P_xt a hg hs hx t).const_mul Complex.I

theorem P_physical_C2 (a : ℝ) (hT : 0 < T) (hg : shapeData T s g) (hs : 4 ≤ s) :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ => P a g (coord p.1 p.2)) (Icc 0 T ×ˢ univ) := by
  have hc : ContDiff ℝ 2 (fun p : ℝ × ℝ => coord p.1 p.2) := by
    unfold coord
    exact (Complex.ofRealCLM.contDiff.comp contDiff_fst).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
  exact (P_C2 a hT hg hs).comp hc.contDiffOn (fun _ hp => coord_mem hp.1 _)


/-! Exact synthesis of the conformal coefficient and its action on a field. -/

theorem fourier_conj {f : ℤ → ℝ → ℂ} {x t : ℝ} {p : ℂ}
    (hf : HasSum (fun n : ℤ => f n x * wallPhase t ^ n) p) :
    HasSum (fun n : ℤ => stripConjugate f n x * wallPhase t ^ n) (conj p) := by
  have hc : conj (wallPhase t) = (wallPhase t)⁻¹ :=
    eq_inv_of_mul_eq_one_left (wallPhase_conj_mul _)
  have h := (Equiv.neg ℤ).hasSum_iff.mpr (hf.map Complex.conjCLE Complex.conjCLE.continuous)
  refine h.congr_fun ?_
  intro n
  change conj (f (-n) x) * wallPhase t ^ n = conj (f (-n) x * wallPhase t ^ (-n))
  rw [map_mul, map_zpow₀, hc, inv_zpow, zpow_neg, inv_inv]

private theorem hasSum_pair_mul {f h : ℤ → ℂ} {p q : ℂ}
    (hf : HasSum f p) (hh : HasSum h q) :
    HasSum (fun nk : ℤ × ℤ => f nk.1 * h nk.2) (p*q) :=
  hf.mul hh (summable_mul_of_summable_norm (f := f) (g := h) hf.summable.norm hh.summable.norm)

theorem fourier_product {f h : ℤ → ℝ → ℂ} {x t : ℝ} {p q : ℂ}
    (hf : HasSum (fun n : ℤ => f n x * wallPhase t ^ n) p)
    (hh : HasSum (fun n : ℤ => h n x * wallPhase t ^ n) q) :
    HasSum (fun n : ℤ => stripProduct f h n x * wallPhase t ^ n) (p*q) := by
  let e : (ℤ × ℤ) ≃ (ℤ × ℤ) :=
    { toFun := fun nk => (nk.2, nk.1 - nk.2)
      invFun := fun ij => (ij.1 + ij.2, ij.1)
      left_inv := by rintro ⟨n,k⟩; simp
      right_inv := by rintro ⟨i,j⟩; simp }
  have hprod := e.hasSum_iff.mpr (hasSum_pair_mul hf hh)
  apply hprod.prod_fiberwise
  intro n
  have he (k : ℤ) :
      f k x * wallPhase t ^ k * (h (n-k) x * wallPhase t ^ (n-k)) =
        f k x * h (n-k) x * wallPhase t ^ n := by
    have hp : wallPhase t ^ k * wallPhase t ^ (n-k) = wallPhase t ^ n := by
      rw [← zpow_add₀ (show wallPhase t ≠ 0 from Complex.exp_ne_zero _), show k + (n-k) = n by omega]
    rw [← hp]
    ring
  have hsum := (hprod.summable.prod_factor n).hasSum
  change HasSum (fun k : ℤ => f k x * wallPhase t ^ k * (h (n-k) x * wallPhase t ^ (n-k)))
    (stripProduct f h n x * wallPhase t ^ n)
  convert! hsum using 1
  change stripProduct f h n x * wallPhase t ^ n =
    ∑' k : ℤ, f k x * wallPhase t ^ k * (h (n-k) x * wallPhase t ^ (n-k))
  simp only [stripProduct, he, tsum_mul_right]

theorem P_potential_fourier (a : ℝ) (hg : shapeData T s g) (hs : 4 ≤ s)
    (hz : z ∈ strip T) :
    HasSum (fun n : ℤ => stripPotential a g n z.re * wallPhase z.im ^ n)
      ((‖P₁ a g z‖^2 : ℝ) : ℂ) := by
  have h := P₁_fourier a hg hs hz
  have hp := fourier_product h (fourier_conj h)
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at hp
  exact hp

theorem P_angularProduct_fourier (a : ℝ) (hg : shapeData T s g) (hs : 4 ≤ s)
    (hz : z ∈ strip T) {u : ℤ → ℝ → ℂ} {U : ℂ}
    (hu : HasSum (fun n : ℤ => u n z.re * wallPhase z.im ^ n) U) :
    HasSum (fun n : ℤ =>
      stripAngularProduct (stripPotential a g) u n z.re * wallPhase z.im ^ n)
      ((‖P₁ a g z‖^2 : ℝ) • U) := by
  rw [Complex.real_smul]
  exact fourier_product (P_potential_fourier a hg hs hz) hu


end FPW.WarpCylinder
