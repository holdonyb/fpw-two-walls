import FPW.RegularInput

noncomputable section
namespace FPW.RegularInput
open Set Filter Metric BoundedContinuousFunction
open scoped Topology


/-- Normalized Bessel mode of integer angular order. The values outside
the fixed reference ball are truncated since the input is local. -/
def mode (R : ℝ) (n : ℤ) (x : ℂ) : ℂ :=
  ((‖x‖ / R : ℝ) : ℂ)^n.natAbs * besselShape n.natAbs ‖x‖ *
    oscExp ((n:ℝ) * x.arg)

theorem shape_bound (n : ℕ) (r : ℝ) :
    |besselShape n r| ≤ 1 + r^2 := by
  have h₀ := abs_le.mp (abs_besselShape_sub_one_le n r)
  have h : r^2 / (4 * ((n:ℝ) + 1)) ≤ r^2 :=
    div_le_self (sq_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [abs_le]
  constructor <;> linarith

theorem mode_bound {R : ℝ} (hR : 0 < R) (n : ℤ) (x : ℂ) :
    ‖mode R n x‖ ≤ (1 + ‖x‖^2) * (‖x‖ / R)^n.natAbs := by
  simp only [mode,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity : 0 ≤ ‖x‖/R), mul_comm (1 + ‖x‖^2)]
  have hp : ‖oscExp ((n:ℝ) * x.arg)‖ = 1 := by simp [oscExp,Complex.norm_exp]
  rw [hp,mul_one]
  exact mul_le_mul_of_nonneg_left (shape_bound _ _) (by positivity)

theorem mode_identity {R : ℝ} (hR : 0 < R) (n : ℤ) (x : ℂ) :
    (besselLeading n.natAbs R : ℂ) * mode R n x =
      (besselJ n.natAbs ‖x‖ : ℂ) * oscExp ((n:ℝ) * x.arg) := by
  have e : besselLeading n.natAbs R * (‖x‖ / R) ^ n.natAbs = besselLeading n.natAbs ‖x‖ := by
    rw [besselLeading,besselLeading,div_mul_eq_mul_div,←mul_pow]
    congr 2
    field_simp
  rw [mode,← mul_assoc,← mul_assoc,← Complex.ofReal_pow,← Complex.ofReal_mul,e,besselJ,
    Complex.ofReal_mul]

theorem summable_mode {R : ℝ} {x : ℂ} (hx : ‖x‖ < R) (v : V) :
    Summable (fun n => v n * mode R n x) := by
  have hp := lt_of_le_of_lt (norm_nonneg x) hx
  have hs := summable_bilateral (by positivity : 0 ≤ ‖x‖ / R) ((div_lt_one hp).mpr hx)
  exact .of_norm_bounded (hs.mul_left (‖v‖ * (1 + ‖x‖^2))) fun n => by
    rw [norm_mul,mul_assoc]
    exact mul_le_mul (norm_coe_le_norm v n) (mode_bound hp n x) (norm_nonneg _) (norm_nonneg _)

def evaluate (R : ℝ) : V →ₗ[ℂ] Field where
  toFun v x := if ‖x‖ < R then ∑' n, v n * mode R n x else 0
  map_add' v w := by
    funext x
    simp only [Pi.add_apply, BoundedContinuousFunction.add_apply,add_mul]
    split
    · exact (summable_mode ‹‖x‖ < R› v).tsum_add (summable_mode ‹‖x‖ < R› w)
    · simp
  map_smul' c v := by
    funext x
    simp only [Pi.smul_apply, BoundedContinuousFunction.smul_apply, RingHom.id_apply,
      smul_eq_mul,mul_assoc]
    split
    · exact (summable_mode ‹‖x‖ < R› v).tsum_mul_left c
    · simp

theorem evaluate_apply {R : ℝ} {x : ℂ} (hx : ‖x‖ < R) (v : V) :
    evaluate R v x = ∑' n, v n * mode R n x := if_pos hx

theorem evaluate_basis {R : ℝ} {x : ℂ} (hx : ‖x‖ < R) (n : ℤ) :
    evaluate R (basis n) x = mode R n x := by
  rw [evaluate_apply hx,tsum_eq_single n]
  · simp [basis_apply]
  · exact fun j hj => by simp [basis_apply,hj]

def base (R : ℝ) : V := (besselLeading 1 R : ℂ) • basis 1

theorem evaluate_base {R : ℝ} {x : ℂ} (hx : ‖x‖ < R) :
    evaluate R (base R) x = besselV0 x := by
  rw [base,map_smul,Pi.smul_apply,smul_eq_mul,evaluate_basis hx]
  have h := mode_identity ((norm_nonneg _).trans_lt hx) 1 x
  simpa only [Int.natAbs_one,Int.cast_one,one_mul,besselJ_one_eq,besselV0_polar] using h

theorem mode_on_polar {R : ℝ} (hR : 0 < R) {r : ℝ} (hr : 0 < r) (θ : ℝ) (n : ℤ) :
    (besselLeading n.natAbs R : ℂ) * mode R n ((r:ℂ) * oscExp θ) =
      (besselJ n.natAbs r : ℂ) * oscExp ((n:ℝ)*θ) := by
  have hn : ‖(r:ℂ) * oscExp θ‖ = r := by
    simp [oscExp, Complex.norm_exp, abs_of_pos hr]
  have hp : oscExp ((r:ℂ) * oscExp θ).arg = oscExp θ := by
    have h := Complex.norm_mul_exp_arg_mul_I ((r:ℂ) * oscExp θ)
    rw [hn] at h
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') h
  have hm (t : ℝ) : oscExp ((n:ℝ)*t) = oscExp t ^ n := by
    unfold oscExp
    rw [← Complex.exp_int_mul]
    push_cast
    ring_nf
  rw [mode_identity hR,hn,hm,hp,hm]

end FPW.RegularInput
