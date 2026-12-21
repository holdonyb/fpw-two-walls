import FPW.WallEndpointShape

/-!
# Endpoint position and derivative with exactly one Sobolev order lost

The input is the same two-ended coefficient vector at order q+1.
Both the position and velocity are evaluated in the order-q algebra.
-/

noncomputable section
namespace FPW.RemoteLayer
open StripPacked EndpointAlg Set

private def weighted (q : ℕ) (T : ℝ) (b : ℤ → ℂ) (g : StripEndpoint) (n : ℤ) :=
  b n * shapeCoeff T (q + 1) g n

private theorem weighted_bound (q : ℕ) (T : ℝ) {b : ℤ → ℂ}
    (hb : ∀ n, ‖b n‖ ≤ stripBracket n) (g : StripEndpoint) :
    shapeData T q (weighted q T b g) ∧ shapeSize T q (weighted q T b g) ≤ ‖g‖ := by
  have hs := shapeCoeff_data T (q + 1) g
  have hle : ∀ n, (shapeWeight T q n * ‖weighted q T b g n‖) ^ 2 ≤
      (shapeWeight T (q+1) n * ‖shapeCoeff T (q + 1) g n‖) ^ 2 := by
    intro n
    have hp := stripBracket_pos' n
    unfold weighted shapeWeight
    rw [norm_mul, pow_succ (stripBracket n) q]
    apply pow_le_pow_left₀ (by positivity)
    calc
      _ ≤ stripBracket n ^ q * Real.sqrt (1 + Real.exp ((n : ℝ) * T) ^ 2) *
          (stripBracket n * ‖shapeCoeff T (q+1) g n‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb n)
          (norm_nonneg _)) (by positivity)
      _ = _ := by ring
  have hsum := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hle hs
  exact ⟨hsum, (Real.sqrt_le_sqrt (hsum.tsum_le_tsum hle hs)).trans_eq
    (shapeCoeff_size T (q+1) g)⟩

private def lower (q : ℕ) (T : ℝ) {b : ℤ → ℂ} (hb : ∀ n, ‖b n‖ ≤ stripBracket n) :
    StripEndpoint →L[ℂ] StripEndpoint := by
  let L : StripEndpoint →ₗ[ℂ] StripEndpoint :=
    { toFun := fun g ↦ packShape (weighted_bound q T hb g).1
      map_add' := by
        intro g h
        apply lp.ext
        funext n
        change shapeWeight T q n • weighted q T b (g + h) n =
          shapeWeight T q n • weighted q T b g n + shapeWeight T q n • weighted q T b h n
        rw [weighted, weighted, weighted, shapeCoeff_add, mul_add, smul_add]
      map_smul' := by
        intro c g
        apply lp.ext
        funext n
        change shapeWeight T q n • weighted q T b (c • g) n =
          c • (shapeWeight T q n • weighted q T b g n)
        rw [weighted, weighted, shapeCoeff_smul, smul_comm c, smul_eq_mul, mul_left_comm] }
  refine L.mkContinuous 1 (fun g ↦ ?_)
  change ‖packShape (weighted_bound q T hb g).1‖ ≤ _
  rw [packShape_norm, one_mul]
  exact (weighted_bound q T hb g).2

private theorem lower_coeff (q : ℕ) (T : ℝ) {b : ℤ → ℂ} (hb : ∀ n, ‖b n‖ ≤ stripBracket n)
    (g : StripEndpoint) : shapeCoeff T q (lower q T hb g) = weighted q T b g :=
  shapeCoeff_packShape (weighted_bound q T hb g).1

private theorem multiplier_one (n : ℤ) : ‖(1 : ℂ)‖ ≤ stripBracket n := by
  exact le_trans (by simp : ‖(1 : ℂ)‖ ≤ 1) (stripBracket_one_le n)

private theorem multiplier_deriv (n : ℤ) : ‖(n : ℂ)‖ ≤ stripBracket n := by
  have h : (n : ℂ) = ((n : ℝ) : ℂ) := (Complex.ofReal_intCast n).symm
  rw [h, Complex.norm_real, Real.norm_eq_abs]
  have hp := stripBracket_pos' n
  nlinarith [stripBracket_sq n, sq_abs (n : ℝ), abs_nonneg (n : ℝ)]

variable (q : ℕ) [NeZero q] (T x a : ℝ)

def position (g : StripEndpoint) : EndpointAlg q :=
  shape q T x a (lower q T (b := fun _ ↦ 1) multiplier_one g)

def velocity (g : StripEndpoint) : EndpointAlg q :=
  position q T x a g + mode q 1 ↑(a * Real.exp x) *
    laurentTrace q T x (lower q T (b := fun n ↦ (n : ℂ)) multiplier_deriv g)

theorem position_zero : position q T x a 0 = mode q 1 ↑(a * Real.exp x) := by
  rw [position, map_zero, shape_zero]

theorem velocity_zero : velocity q T x a 0 = mode q 1 ↑(a * Real.exp x) := by
  rw [velocity, position_zero, map_zero, map_zero, mul_zero, add_zero]

theorem position_analytic (g : StripEndpoint) : AnalyticAt ℝ (position q T x a) g :=
  (shape_analyticAt q T x a _).comp
    (((lower q T (b := fun _ ↦ 1) multiplier_one).restrictScalars ℝ).analyticAt g)

theorem velocity_analytic (g : StripEndpoint) : AnalyticAt ℝ (velocity q T x a) g := by
  have hd := (((lower q T (b := fun n ↦ (n : ℂ)) multiplier_deriv).restrictScalars ℝ).analyticAt g)
  have ht := (((laurentTrace q T x).restrictScalars ℝ).analyticAt _).comp hd
  exact (position_analytic q T x a g).fun_add
    (EndpointAlg.analyticAt_mul (analyticAt_const (v := mode q 1 ↑(a * Real.exp x))) ht)

theorem position_eval (g : StripEndpoint) (θ : ℝ) (hx : x ∈ Icc 0 T) :
    eval q θ (position q T x a g) =
      WarpCylinder.P a (shapeCoeff T (q+1) g) (WarpCylinder.coord x θ) := by
  rw [position, eval_shape q T x a _ θ hx, lower_coeff]
  have he : weighted q T (fun _ ↦ 1) g = shapeCoeff T (q + 1) g := by
    funext n
    exact one_mul _
  rw [he]

theorem velocity_eval (g : StripEndpoint) (θ : ℝ) (hx : x ∈ Icc 0 T) :
    eval q θ (velocity q T x a g) =
      WarpCylinder.P₁ a (shapeCoeff T (q+1) g) (WarpCylinder.coord x θ) := by
  have hd : ∀ z, WarpCylinder.jet (weighted q T (fun n ↦ (n : ℂ)) g) 0 z =
      WarpCylinder.jet (shapeCoeff T (q+1) g) 1 z := by
    intro z
    simp only [WarpCylinder.jet, WarpCylinder.mode, weighted, pow_zero, one_mul, pow_one]
  rw [velocity, map_add, position_eval q T x a g θ hx, map_mul, eval_mode,
    eval_laurentTrace q T x _ θ hx, lower_coeff, hd, WarpCylinder.P₁, WarpCylinder.P,
    WarpCylinder.coord, Complex.exp_add, EndpointAlg.phase, Int.cast_one, one_mul,
    Complex.ofReal_mul, Complex.ofReal_exp]
  ring

end FPW.RemoteLayer
