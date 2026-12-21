import FPW.RegularLift
import FPW.RegularWave

/-!
Evaluation of regular local waves in a Banach algebra. Multiplicative
observations commute with both series, including at a zero of the curve.
-/

noncomputable section
namespace FPW.IncidentRead
open RegularInput RegularLift RegularSeriesShape
open scoped Topology

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]

def read (R : ℝ) (X Y : A) : V →L[ℂ] A :=
  plus ((R:ℂ)⁻¹ • X) (X * Y) + minus ((R:ℂ)⁻¹ • Y) (X * Y)

variable [CompleteSpace A] {X Y : A} {R : ℝ}

theorem read_analytic (hX : Decays ((R:ℂ)⁻¹ • X)) (hY : Decays ((R:ℂ)⁻¹ • Y)) :
    AnalyticAt ℂ (fun p : A × A => read R p.1 p.2) (X,Y) := by
  have a := (ContinuousLinearMap.fst ℂ A A).analyticAt (X,Y)
  have b := (ContinuousLinearMap.snd ℂ A A).analyticAt (X,Y)
  have c : AnalyticAt ℂ (fun _ : A × A => (R:ℂ)⁻¹) (X,Y) := analyticAt_const
  have p := (plus_analytic hX (X*Y)).comp (x := (X,Y))
    (f := fun q : A × A => ((R:ℂ)⁻¹ • q.1, q.1*q.2)) ((c.smul a).prod (a.mul b))
  have m := (minus_analytic hY (X*Y)).comp (x := (X,Y))
    (f := fun q : A × A => ((R:ℂ)⁻¹ • q.2, q.1*q.2)) ((c.smul b).prod (a.mul b))
  exact p.add m

theorem mode_nat (R : ℝ) (x : ℂ) (n : ℕ) :
    mode R n x = ((R:ℂ)⁻¹ * x)^n * besselShape n ‖x‖ := by
  have h : (‖x‖ : ℂ) * oscExp x.arg = x := Complex.norm_mul_exp_arg_mul_I x
  have he : (R:ℂ)⁻¹ * x = ((‖x‖ / R : ℝ):ℂ) * oscExp x.arg := by
    rw [Complex.ofReal_div, div_eq_mul_inv, mul_comm _ (R:ℂ)⁻¹, mul_assoc, h]
  rw [mode, Int.natAbs_natCast, ← angular, angular_nat, he, mul_pow]
  ring

theorem mode_neg (R : ℝ) (x : ℂ) (n : ℕ) :
    mode R (-(n:ℤ)) x = ((R:ℂ)⁻¹ * star x)^n * besselShape n ‖x‖ := by
  have h : (‖x‖ : ℂ) * oscExp x.arg = x := Complex.norm_mul_exp_arg_mul_I x
  have hs : (‖x‖ : ℂ) * oscExp (-x.arg) = star x := by
    simpa only [star_mul,osc_star,Complex.star_def,Complex.conj_ofReal,mul_comm]
      using congrArg star h
  have he : (R:ℂ)⁻¹ * star x = ((‖x‖ / R : ℝ):ℂ) * oscExp (-x.arg) := by
    rw [Complex.ofReal_div, div_eq_mul_inv, mul_comm _ (R:ℂ)⁻¹, mul_assoc, hs]
  rw [mode, Int.natAbs_neg, Int.natAbs_natCast, Int.cast_neg, neg_mul, ← mul_neg,
    ← angular,angular_nat,he,mul_pow]
  ring

private theorem inner_val (n : ℕ) (v : V) (ι : ℕ → ℤ)
    (f : A →L[ℂ] ℂ) (h1 : f 1 = 1) (hm : ∀ a b, f (a*b) = f a * f b)
    (x z : A) (r : ℝ) (hz : f z = ((r^2:ℝ):ℂ)) :
    f (∑' m : ℕ, (v (ι n) * (d (ι n).natAbs m : ℂ)) • (x * z ^ m)) =
      v (ι n) * (f x * besselShape (ι n).natAbs r) := by
  have hp (m : ℕ) : f (z^m) = (f z)^m := by
    induction m with
    | zero => simp [h1]
    | succ m ih => rw [pow_succ, hm, ih, pow_succ]
  have h := f.hasSum (block_inner ι x z v n)
  rw [show (∑' m : ℕ, (v (ι n) * (d (ι n).natAbs m : ℂ)) • (x * z^m)) =
      x * diagonal ι z v n from (block_inner ι x z v n).tsum_eq]
  refine h.unique ?_
  refine (((Complex.ofRealCLM.hasSum (hasSum_besselShape (ι n).natAbs r)).mul_left
    (f x)).mul_left (v (ι n))).congr_fun fun m => ?_
  rw [coeff, map_smul, smul_eq_mul, hm, hp, hz]
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

private theorem plus_eq (hX : Decays ((R:ℂ)⁻¹ • X)) (f : A →L[ℂ] ℂ) (h1 : f 1 = 1) (hm : ∀ a b, f (a*b) = f a * f b)
    (hc : f Y = star (f X)) (v : V) : HasSum (fun n : ℕ => v (n:ℤ) * mode R n (f X))
      (f (plus ((R:ℂ)⁻¹ • X) (X*Y) v)) := by
  have hp (x : A) (n : ℕ) : f (x^n) = (f x)^n := by
    induction n with
    | zero => simp [h1]
    | succ n ih => rw [pow_succ, hm, ih, pow_succ]
  have hz : f (X*Y) = ((‖f X‖ ^ 2 : ℝ) : ℂ) := by
    rw [hm,hc,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  refine (f.hasSum (plus_hasSum hX (X*Y) v)).congr_fun fun n => ?_
  have h := inner_val n v (fun k => (k:ℤ)) f h1 hm (((R:ℂ)⁻¹ • X)^n) (X*Y) ‖f X‖ hz
  simp only [Int.natAbs_natCast,hp,map_smul,smul_eq_mul] at h
  rw [mode_nat,h]

private theorem minus_eq (hY : Decays ((R:ℂ)⁻¹ • Y)) (f : A →L[ℂ] ℂ) (h1 : f 1 = 1) (hm : ∀ a b, f (a*b) = f a * f b)
    (hc : f Y = star (f X)) (v : V) : HasSum (fun n : ℕ => v (-(↑n+1)) * mode R (-(↑n+1)) (f X))
      (f (minus ((R:ℂ)⁻¹ • Y) (X*Y) v)) := by
  have hp (x : A) (n : ℕ) : f (x^n) = (f x)^n := by
    induction n with
    | zero => simp [h1]
    | succ n ih => rw [pow_succ, hm, ih, pow_succ]
  have hz : f (X*Y) = ((‖f X‖ ^ 2 : ℝ) : ℂ) := by
    rw [hm,hc,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  refine (f.hasSum (minus_hasSum hY (X*Y) v)).congr_fun fun n => ?_
  have h := inner_val (n+1) v (fun k => -(k:ℤ)) f h1 hm (((R:ℂ)⁻¹ • Y)^(n+1))
    (X*Y) ‖f X‖ hz
  simp only [Int.natAbs_neg,Int.natAbs_natCast,hp,map_smul,smul_eq_mul,hc] at h
  rw [← Nat.cast_one (R := ℤ), ← Nat.cast_add, mode_neg, h]

theorem read_val (_hR : 0 < R) (hX : Decays ((R:ℂ)⁻¹ • X)) (hY : Decays ((R:ℂ)⁻¹ • Y))
    (f : A →L[ℂ] ℂ) (h1 : f 1 = 1) (hm : ∀ a b, f (a*b) = f a * f b)
    (hc : f Y = star (f X)) (hr : ‖f X‖ < R) (v : V) :
    f (read R X Y v) = RegularInput.evaluate R v (f X) := by
  have p := plus_eq hX f h1 hm hc v
  have m := minus_eq hY f h1 hm hc v
  have t := tsum_of_nat_of_neg_add_one (f := fun k : ℤ => v k * mode R k (f X))
    p.summable m.summable
  rw [read, add_apply, map_add, evaluate_apply hr, t, p.tsum_eq, m.tsum_eq]

end FPW.IncidentRead
