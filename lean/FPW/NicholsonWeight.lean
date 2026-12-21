import FPW.Nicholson
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-! The weight after x = sinh(t), and its equation on the real half-line. -/
namespace FPW.Nicholson

open Real Set

/-- Subexponential growth suffices for all differentiations under the integral. -/
def Slow (f : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → |f x| ≤ C * exp (ε * x)

namespace Slow

variable {f g : ℝ → ℝ}

theorem const (a : ℝ) : Slow (fun _ => a) := by
  intro ε hε
  refine ⟨|a| + 1, by positivity, fun x hx => ?_⟩
  have h := one_le_exp_iff.mpr (mul_nonneg hε.le hx)
  exact (le_add_of_nonneg_right zero_le_one).trans (le_mul_of_one_le_right (by positivity) h)

theorem linear : Slow (fun x => x) := by
  intro ε hε
  refine ⟨ε⁻¹, inv_pos.mpr hε, fun x hx => ?_⟩
  rw [abs_of_nonneg hx, inv_mul_eq_div, le_div_iff₀ hε]
  linarith only [add_one_le_exp (ε * x)]

theorem add (hf : Slow f) (hg : Slow g) : Slow (fun x => f x + g x) := by
  intro ε hε
  obtain ⟨C, hc, hfc⟩ := hf ε hε
  obtain ⟨D, hd, hgd⟩ := hg ε hε
  refine ⟨C+D, add_pos hc hd, fun x hx => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hfc x hx) (hgd x hx))

theorem neg (hf : Slow f) : Slow (fun x => -f x) := by
  simpa only [Slow, abs_neg] using hf

theorem sub (hf : Slow f) (hg : Slow g) : Slow (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem mul (hf : Slow f) (hg : Slow g) : Slow (fun x => f x * g x) := by
  intro ε hε
  obtain ⟨C, hc, hfc⟩ := hf _ (half_pos hε)
  obtain ⟨D, hd, hgd⟩ := hg _ (half_pos hε)
  refine ⟨C*D, mul_pos hc hd, fun x hx => ?_⟩
  rw [abs_mul]
  refine (mul_le_mul (hfc x hx) (hgd x hx) (abs_nonneg _) (by positivity)).trans ?_
  rw [mul_mul_mul_comm, ← exp_add, show ε / 2 * x + ε / 2 * x = ε * x by ring]

theorem pow (hf : Slow f) (n : ℕ) : Slow (fun x => f x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem div (hf : Slow f) (hg : ∀ x : ℝ, 0 ≤ x → 1 ≤ g x) :
    Slow (fun x => f x / g x) := by
  intro ε hε
  obtain ⟨C, hc, hfc⟩ := hf ε hε
  refine ⟨C, hc, fun x hx => ?_⟩
  rw [abs_div]
  exact (div_le_self (abs_nonneg _) ((hg x hx).trans (le_abs_self _))).trans (hfc x hx)

theorem of_bound (hg : Slow g) (h : ∀ x : ℝ, 0 ≤ x → |f x| ≤ |g x|) : Slow f := by
  intro ε hε
  obtain ⟨C, hc, hgc⟩ := hg ε hε
  exact ⟨C, hc, fun x hx => (h x hx).trans (hgc x hx)⟩

theorem scaled_bound (hf : Slow f) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, a ≤ r → ∀ z : ℝ, 0 ≤ z → |f (z/r)| ≤ C * exp z := by
  obtain ⟨C, hc, hfc⟩ := hf a ha
  refine ⟨C, hc, fun r hr z hz => ?_⟩
  have hr' := ha.trans_le hr
  refine (hfc _ (div_nonneg hz hr'.le)).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr ?_) hc.le)
  rw [← mul_div_assoc, div_le_iff₀ hr']
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hr hz

end Slow

noncomputable def order (n : ℕ) : ℝ := 2 * (n : ℝ)
noncomputable def potential (n : ℕ) : ℝ := (1 - order n ^ 2) / 4
noncomputable def w (n : ℕ) (x : ℝ) : ℝ := cosh (order n * arsinh x) / cosh (arsinh x)
noncomputable def w₁ (n : ℕ) (x : ℝ) : ℝ :=
  (order n * sinh (order n * arsinh x) - x * w n x) / (1 + x^2)
noncomputable def w₂ (n : ℕ) (x : ℝ) : ℝ :=
  -(3*x*w₁ n x + 4*potential n*w n x) / (1+x^2)
noncomputable def w₃ (n : ℕ) (x : ℝ) : ℝ :=
  -(5*x*w₂ n x + (3+4*potential n)*w₁ n x) / (1+x^2)

@[simp] theorem w_zero (n : ℕ) : w n 0 = 1 := by simp [w]
@[simp] theorem w₁_zero (n : ℕ) : w₁ n 0 = 0 := by simp [w₁]

private theorem exp_order_bound (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    exp (order n * arsinh x) ≤ (2*x+1) ^ (2*n) := by
  have he : √(1 + x^2) ≤ 1 + x := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by linarith only [hx]⟩
  rw [show order n = ((2*n : ℕ) : ℝ) by simp [order], Real.exp_nat_mul, exp_arsinh]
  exact pow_le_pow_left₀ (by positivity) (by linarith only [he]) _

private theorem slow_aux : Slow (fun x => 2*x+1) :=
  ((Slow.const 2).mul Slow.linear).add (Slow.const 1)

theorem w_slow (n : ℕ) : Slow (w n) := by
  have hc : Slow (fun x => cosh (order n * arsinh x)) := by
    apply (slow_aux.pow (2*n)).of_bound
    intro x hx
    have hp : 0 ≤ order n * arsinh x := mul_nonneg
      (by unfold order; positivity) (arsinh_nonneg_iff.mpr hx)
    rw [abs_of_pos (cosh_pos _)]
    refine le_trans ?_ ((exp_order_bound n hx).trans (le_abs_self _))
    rw [← cosh_add_sinh]
    exact le_add_of_nonneg_right (sinh_nonneg_iff.mpr hp)
  exact hc.div (g := fun x => cosh (arsinh x)) (fun _ _ => one_le_cosh _)

theorem w₁_slow (n : ℕ) : Slow (w₁ n) := by
  have hs : Slow (fun x => sinh (order n * arsinh x)) := by
    apply (slow_aux.pow (2*n)).of_bound
    intro x hx
    have hp : 0 ≤ order n * arsinh x := mul_nonneg
      (by unfold order; positivity) (arsinh_nonneg_iff.mpr hx)
    rw [abs_of_nonneg (sinh_nonneg_iff.mpr hp)]
    refine le_trans ?_ ((exp_order_bound n hx).trans (le_abs_self _))
    rw [← cosh_add_sinh]
    exact le_add_of_nonneg_left (cosh_pos _).le
  exact (((Slow.const (order n)).mul hs).sub (Slow.linear.mul (w_slow n))).div
    (g := fun x => 1+x^2) (fun _ _ => le_add_of_nonneg_right (sq_nonneg _))

theorem w₂_slow (n : ℕ) : Slow (w₂ n) :=
  ((((Slow.const 3).mul Slow.linear).mul (w₁_slow n)).add
    ((Slow.const (4 * potential n)).mul (w_slow n))).neg.div
    (g := fun x => 1+x^2) (fun _ _ => le_add_of_nonneg_right (sq_nonneg _))

theorem w₃_slow (n : ℕ) : Slow (w₃ n) :=
  ((((Slow.const 5).mul Slow.linear).mul (w₂_slow n)).add
    ((Slow.const (3 + 4 * potential n)).mul (w₁_slow n))).neg.div
    (g := fun x => 1+x^2) (fun _ _ => le_add_of_nonneg_right (sq_nonneg _))

theorem w_deriv (n : ℕ) (x : ℝ) : HasDerivAt (w n) (w₁ n x) x := by
  have hu := hasDerivAt_arsinh x
  rw [← cosh_arsinh] at hu
  have hd := ((hu.const_mul (order n)).cosh).div hu.cosh (cosh_pos _).ne'
  convert! hd using 1
  rw [cosh_sq (arsinh x), sinh_arsinh]
  unfold w₁ w
  have hc := cosh_pos (arsinh x)
  field_simp
  ring

private theorem deriv_frac {f : ℝ → ℝ} {x y : ℝ} (h : HasDerivAt f y x) :
    HasDerivAt (fun s => f s / (1+s^2))
      ((y - 2*x*(f x / (1+x^2))) / (1+x^2)) x := by
  have hd : HasDerivAt (fun s : ℝ => 1+s^2) (2*x) x := by
    convert! ((hasDerivAt_id' x).pow 2).const_add 1 using 1
    simp
  convert! h.div hd (by positivity) using 1
  field_simp

theorem w₁_deriv (n : ℕ) (x : ℝ) : HasDerivAt (w₁ n) (w₂ n x) x := by
  have hu := hasDerivAt_arsinh x
  rw [← cosh_arsinh] at hu
  have hv : HasDerivAt (fun s => order n * sinh (order n * arsinh s))
      (order n^2 * w n x) x := by
    convert! ((hu.const_mul (order n)).sinh.const_mul (order n)) using 1
    unfold w
    ring
  have hd := deriv_frac (hv.sub ((hasDerivAt_id' x).mul (w_deriv n x)))
  convert! hd using 1
  simp only [Pi.sub_apply, Pi.mul_apply]
  unfold w₂ w₁ potential
  ring

theorem w₂_deriv (n : ℕ) (x : ℝ) : HasDerivAt (w₂ n) (w₃ n x) x := by
  have hd := deriv_frac (((((hasDerivAt_id' x).const_mul 3).mul (w₁_deriv n x)).add
    ((w_deriv n x).const_mul (4 * potential n))).neg)
  convert! hd using 1
  simp only [Pi.neg_apply, Pi.add_apply, Pi.mul_apply]
  unfold w₃ w₂
  ring

theorem w₃_cont (n : ℕ) : Continuous (w₃ n) := by
  have h₁ : Continuous (w₁ n) := continuous_iff_continuousAt.mpr
    (fun x => (w₁_deriv n x).continuousAt)
  have h₂ : Continuous (w₂ n) := continuous_iff_continuousAt.mpr
    (fun x => (w₂_deriv n x).continuousAt)
  unfold w₃
  fun_prop (disch := intro x; positivity)

theorem w_cont (n : ℕ) : Continuous (w n) :=
  continuous_iff_continuousAt.mpr (fun x => (w_deriv n x).continuousAt)

theorem w₁_cont (n : ℕ) : Continuous (w₁ n) :=
  continuous_iff_continuousAt.mpr (fun x => (w₁_deriv n x).continuousAt)

theorem w₂_cont (n : ℕ) : Continuous (w₂ n) :=
  continuous_iff_continuousAt.mpr (fun x => (w₂_deriv n x).continuousAt)

/-- The derivative of x times the weight equation, in the precise form needed
to cancel the derivative of the boundary term against the radial equation. -/
theorem weight_identity (n : ℕ) (x : ℝ) :
    (w₂ n x + x*w₃ n x) + x^3*w₃ n x + 6*x^2*w₂ n x +
      (6+4*potential n)*x*w₁ n x + 4*potential n*w n x = 0 := by
  have h₁ : (1+x^2)*w₂ n x = -(3*x*w₁ n x + 4*potential n*w n x) := by
    unfold w₂
    rw [mul_div_cancel₀ _ (by positivity : 1+x^2 ≠ 0)]
  have h₂ : (1+x^2)*w₃ n x = -(5*x*w₂ n x + (3+4*potential n)*w₁ n x) := by
    unfold w₃
    rw [mul_div_cancel₀ _ (by positivity : 1+x^2 ≠ 0)]
  linarith only [h₁, congrArg (x * ·) h₂]

end FPW.Nicholson
