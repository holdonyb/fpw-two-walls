import FPW.NicholsonMean

/-! Linear moment calculus for the scaled Nicholson integral. -/
namespace FPW.Nicholson

open Real MeasureTheory Filter Set
open scoped Topology

structure Test (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  growth : Slow f

namespace Test

variable {f g : ℝ → ℝ}

theorem lin (hf : Test f) (hg : Test g) (a b : ℝ) :
    Test (fun x => a * f x + b * g x) :=
  ⟨(hf.cont.const_mul a).add (hg.cont.const_mul b),
    ((Slow.const a).mul hf.growth).add ((Slow.const b).mul hg.growth)⟩

theorem avg_lin (hf : Test f) (hg : Test g) (a b : ℝ) {r : ℝ} (hr : 0 < r) :
    avg (fun x => a * f x + b * g x) r = a * avg f r + b * avg g r := by
  have h₁ := avg_integrable hf.cont hf.growth hr
  have h₂ := avg_integrable hg.cont hg.growth hr
  have he (z : ℝ) : kernel z * (a * f (z/r) + b * g (z/r)) =
      a * (kernel z * f (z/r)) + b * (kernel z * g (z/r)) := by ring
  unfold avg
  simp_rw [he]
  rw [integral_add (Integrable.const_mul h₁ a) (Integrable.const_mul h₂ b),
    integral_const_mul, integral_const_mul]

end Test

noncomputable def v₁ (n : ℕ) (x : ℝ) := x * w₁ n x
noncomputable def v₂ (n : ℕ) (x : ℝ) := x^2 * w₂ n x
noncomputable def v₃ (n : ℕ) (x : ℝ) := x^3 * w₃ n x

theorem w_test (n : ℕ) : Test (w n) := ⟨w_cont n, w_slow n⟩
theorem v₁_test (n : ℕ) : Test (v₁ n) :=
  ⟨continuous_id.mul (w₁_cont n), Slow.linear.mul (w₁_slow n)⟩
theorem v₂_test (n : ℕ) : Test (v₂ n) :=
  ⟨(continuous_id.pow 2).mul (w₂_cont n), (Slow.linear.pow 2).mul (w₂_slow n)⟩
theorem v₃_test (n : ℕ) : Test (v₃ n) :=
  ⟨(continuous_id.pow 3).mul (w₃_cont n), (Slow.linear.pow 3).mul (w₃_slow n)⟩

theorem avg_w_deriv (n : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (avg (w n)) (-avg (v₁ n) r / r) r :=
  avg_deriv (w_deriv n) (w₁_cont n) (w_slow n) (w₁_slow n) hr

theorem avg_v₁_deriv (n : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (avg (v₁ n)) (-(avg (v₁ n) r + avg (v₂ n) r) / r) r := by
  have hd (x : ℝ) : HasDerivAt (v₁ n) (w₁ n x + x * w₂ n x) x := by
    convert! (hasDerivAt_id' x).mul (w₁_deriv n x) using 1
    ring
  have hx := avg_deriv hd ((w₁_cont n).add (continuous_id.mul (w₂_cont n)))
    (v₁_test n).growth ((w₁_slow n).add (Slow.linear.mul (w₂_slow n))) hr
  have he : (fun x => x * (w₁ n x + x * w₂ n x)) =
      (fun x => 1 * v₁ n x + 1 * v₂ n x) := by
    funext x
    unfold v₁ v₂
    ring
  rw [he, (v₁_test n).avg_lin (v₂_test n) 1 1 hr, one_mul, one_mul] at hx
  exact hx

theorem avg_v₂_deriv (n : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (avg (v₂ n)) (-(2 * avg (v₂ n) r + avg (v₃ n) r) / r) r := by
  have hd (x : ℝ) : HasDerivAt (v₂ n) (2*x*w₂ n x + x^2*w₃ n x) x := by
    convert! ((hasDerivAt_id' x).pow 2).mul (w₂_deriv n x) using 1
    simp
  have hx := avg_deriv hd
    (((continuous_id.const_mul 2).mul (w₂_cont n)).add ((continuous_id.pow 2).mul (w₃_cont n)))
    (v₂_test n).growth ((((Slow.const 2).mul Slow.linear).mul (w₂_slow n)).add
      ((Slow.linear.pow 2).mul (w₃_slow n))) hr
  have he : (fun x => x * (2*x*w₂ n x + x^2*w₃ n x)) =
      (fun x => 2 * v₂ n x + 1 * v₃ n x) := by
    funext x
    unfold v₂ v₃
    ring
  rw [he, (v₂_test n).avg_lin (v₃_test n) 2 1 hr, one_mul] at hx
  exact hx

noncomputable def combination (n : ℕ) (r x : ℝ) : ℝ :=
  (4*potential n)*w n x + 1*((6+4*potential n+4*r^2)*v₁ n x +
    1*(6*v₂ n x + 1*v₃ n x))

theorem combination_test (n : ℕ) (r : ℝ) : Test (combination n r) :=
  (w_test n).lin ((v₁_test n).lin ((v₂_test n).lin (v₃_test n) 6 1)
    (6+4*potential n+4*r^2) 1) (4*potential n) 1

theorem avg_combination (n : ℕ) {r : ℝ} (hr : 0 < r) :
    avg (combination n r) r =
      (4*potential n)*avg (w n) r + (6+4*potential n+4*r^2)*avg (v₁ n) r +
      6*avg (v₂ n) r + avg (v₃ n) r := by
  unfold combination
  rw [(w_test n).avg_lin ((v₁_test n).lin ((v₂_test n).lin (v₃_test n) 6 1)
      (6+4*potential n+4*r^2) 1) (4*potential n) 1 hr,
    (v₁_test n).avg_lin ((v₂_test n).lin (v₃_test n) 6 1) (6+4*potential n+4*r^2) 1 hr,
    (v₂_test n).avg_lin (v₃_test n) 6 1 hr]
  ring

theorem combination_eq (n : ℕ) (r x : ℝ) :
    combination n r x = 4*r^2*x*w₁ n x - (w₂ n x + x*w₃ n x) := by
  unfold combination v₁ v₂ v₃
  linarith only [weight_identity n x]

end FPW.Nicholson
