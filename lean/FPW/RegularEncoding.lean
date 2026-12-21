import FPW.RegularSeries
import FPW.RegularEvaluation

noncomputable section
namespace FPW.RegularInput
open RegularFourier MeasureTheory AddCircle
open scoped Real
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
open Set Filter Metric BoundedContinuousFunction
open scoped Topology


/-- All actual array fields solve the Helmholtz equation on the larger ball.
The ambient fields themselves may have completely arbitrary global growth. -/
def onBall (A : ℝ) : Submodule ℂ Field where
  carrier := {u | Helmholtz 1 u (ball 0 (5*A))}
  zero_mem' := Helmholtz.zero _ _
  add_mem' hu hv := Helmholtz.add hu hv isOpen_ball
  smul_mem' c _ hu := Helmholtz.smul hu c

variable {A : ℝ} (hA : 0 < A)

theorem regular (u : onBall A) : Helmholtz 1 u.val (ball 0 (5*A)) := u.2

theorem coeff_pos_test (hA : 0 < A) (n : ℤ) :
    ∃ r ∈ Ioo 0 (5*A), (besselJ n.natAbs r : ℂ) ≠ 0 := by
  let r := min 1 A
  have hr : 0 < r := lt_min one_pos hA
  have hr' : r ^ 2 ≤ 1 := pow_le_one₀ hr.le (min_le_left _ _)
  refine ⟨r,⟨hr,by linarith [show r ≤ A from min_le_right _ _]⟩,?_⟩
  exact Complex.ofReal_ne_zero.mpr (besselJ_pos_of_order _ hr (by
    linarith [Nat.cast_nonneg (α := ℝ) n.natAbs])).ne'

include hA

theorem controls (u : onBall A) : ∃ B : ℝ, ∀ z ∈ closedBall (0 : ℂ) (9/2*A), ‖u.val z‖ ≤ B :=
  (isCompact_closedBall _ _).exists_bound_of_continuousOn ((regular u).1.continuousOn.mono
    (closedBall_subset_ball (by linarith)))

theorem coeff_norm_exp {u : onBall A} {B : ℝ}
    (hb : ∀ z ∈ closedBall (0 : ℂ) (9/2*A), ‖u.val z‖ ≤ B) (n : ℤ) :
    ‖scalar u.val (5*A) n * (besselLeading n.natAbs (4*A) : ℂ)‖ ≤
      evalConstant (9/2*A) * B * (8/9)^n.natAbs := by
  rw [norm_mul,Complex.norm_of_nonneg (leading_nonneg _ (by positivity))]
  exact scalar_4A_bound hA (regular u) n hb

theorem coeff_norm {u : onBall A} {B : ℝ}
    (hb : ∀ z ∈ closedBall (0 : ℂ) (9/2*A), ‖u.val z‖ ≤ B) (n : ℤ) :
    ‖scalar u.val (5*A) n * (besselLeading n.natAbs (4*A) : ℂ)‖ ≤
      evalConstant (9/2*A) * B := by
  have hB := (norm_nonneg _).trans (hb 0 (mem_closedBall_self (by positivity)))
  have hC := evalConstant_pos (show 0 < 9/2*A by positivity)
  exact (coeff_norm_exp hA (u := u) hb n).trans (mul_le_of_le_one_right
    (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)))

/-- Fourier extraction is linear on the subspace of true solutions. This
proof uses a nonvanishing test circle which may depend on the mode. -/
theorem scalar_add (u v : onBall A) (n : ℤ) :
    scalar (u+v).val (5*A) n = scalar u.val (5*A) n + scalar v.val (5*A) n := by
  obtain ⟨r,hr,hj⟩ := coeff_pos_test hA n
  apply mul_right_cancel₀ hj
  rw [add_mul, ← coeff_eq_besselJ (regular (u+v)) n hr,
    ← coeff_eq_besselJ (regular u) n hr, ← coeff_eq_besselJ (regular v) n hr,
    coeff_eq_fourierCoeff, coeff_eq_fourierCoeff, coeff_eq_fourierCoeff]
  have hr' : |r| < 5*A := by rw [abs_of_pos hr.1]; exact hr.2
  exact congrFun (fourierCoeff.add
    ((continuous_circleTrace (regular u) hr').integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((continuous_circleTrace (regular v) hr').integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))) n

theorem scalar_smul (u : onBall A) (c : ℂ) (n : ℤ) :
    scalar (c • u).val (5*A) n = c * scalar u.val (5*A) n := by
  obtain ⟨r,hr,hj⟩ := coeff_pos_test hA n
  apply mul_right_cancel₀ hj
  rw [mul_assoc, ← coeff_eq_besselJ (regular (c • u)) n hr,
    ← coeff_eq_besselJ (regular u) n hr, coeff_eq_fourierCoeff, coeff_eq_fourierCoeff]
  exact fourierCoeff.const_smul (circleTrace u.val r) c n

def encode (hA : 0 < A) : onBall A →ₗ[ℂ] V where
  toFun u := pack (fun n => scalar u.val (5*A) n * (besselLeading n.natAbs (4*A) : ℂ))
    (coeff_norm hA (u := u) (controls hA u).choose_spec)
  map_add' u v := by
    apply BoundedContinuousFunction.ext
    intro n
    simp only [pack_apply,BoundedContinuousFunction.add_apply,scalar_add hA,add_mul]
  map_smul' c u := by
    apply BoundedContinuousFunction.ext
    intro n
    simp only [pack_apply,BoundedContinuousFunction.smul_apply,scalar_smul hA, RingHom.id_apply,
      smul_eq_mul,mul_assoc]

theorem encoded_coeff (u : onBall A) (n : ℤ) :
    encode hA u n = scalar u.val (5*A) n * (besselLeading n.natAbs (4*A) : ℂ) := rfl

theorem encoded_norm {u : onBall A} {B : ℝ}
    (hb : ∀ z ∈ closedBall (0 : ℂ) (9/2*A), ‖u.val z‖ ≤ B) :
    ‖encode hA u‖ ≤ evalConstant (9/2*A) * B := by
  have hB := (norm_nonneg _).trans (hb 0 (mem_closedBall_self (by positivity)))
  have hC := evalConstant_pos (show 0 < 9/2*A by positivity)
  exact (BoundedContinuousFunction.norm_le (by positivity)).mpr (coeff_norm hA (u := u) hb)

theorem encoded_rotation (u : onBall A) :
    AnalyticAt ℝ (fun α => rotation α (encode hA u)) 0 := by
  obtain ⟨B,hb⟩ := controls hA u
  have hB := (norm_nonneg _).trans (hb 0 (mem_closedBall_self (by positivity)))
  have hC := evalConstant_pos (show 0 < 9/2*A by positivity)
  exact rotation_analytic (by norm_num) (by norm_num) (by positivity)
    (coeff_norm_exp hA (u := u) hb)

theorem evaluate_encode (u : onBall A) {x : ℂ} (hx : ‖x‖ < 4*A) :
    evaluate (4*A) (encode hA u) x = u.val x := by
  rw [evaluate_apply hx]
  have hh := hasSum_besselJ (regular u) (show ‖x‖ ∈ Ico 0 (5*A) from
    ⟨norm_nonneg _,by linarith⟩) x.arg
  rw [show (‖x‖ : ℂ) * oscExp x.arg = x from Complex.norm_mul_exp_arg_mul_I x] at hh
  rw [← hh.tsum_eq]
  apply tsum_congr
  intro n
  rw [encoded_coeff, mul_assoc, mode_identity (by positivity),mul_assoc]

end FPW.RegularInput
