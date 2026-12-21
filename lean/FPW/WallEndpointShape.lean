import FPW.WallEndpoint
import FPW.WarpCylinder

/-!
# Conjugation and the conformal chart in the boundary algebra

All evaluations use the real cylinder, including both limiting circles.
-/

noncomputable section

open Set
open scoped ComplexConjugate

namespace FPW
namespace EndpointAlg

open StripPacked

variable {q : ℕ} [NeZero q]

theorem norm_eq_coeff (U : EndpointAlg q) :
    ‖U‖ = factor q * Real.sqrt (∑' n, (stripBracket n ^ q * ‖coeff U n‖) ^ 2) := by
  rw [coeff, endpoint_norm]
  exact norm_eq U

theorem coeff_summable (U : EndpointAlg q) :
    Summable (fun n => (stripBracket n ^ q * ‖coeff U n‖) ^ 2) :=
  endpoint_summable q (toEndpoint q U)

theorem coeff_real_smul (c : ℝ) (U : EndpointAlg q) (n : ℤ) :
    coeff (c • U) n = c • coeff U n := by
  rw [← Complex.coe_smul, coeff_smul, Complex.real_smul]

private theorem bracket_neg (n : ℤ) : stripBracket (-n) = stripBracket n := by
  simp only [stripBracket, stripFreq_eq, Int.cast_neg, abs_neg]

private theorem summable_flip (U : EndpointAlg q) :
    Summable (fun n => (stripBracket n ^ q * ‖conj (coeff U (-n))‖) ^ 2) := by
  have hs := (Equiv.neg ℤ).summable_iff.mpr (coeff_summable U)
  simpa only [Function.comp_def, Equiv.neg_apply, bracket_neg, Complex.norm_conj] using hs

private def flip (U : EndpointAlg q) : EndpointAlg q :=
  ofEndpoint q (packEnd q (z := fun n => conj (coeff U (-n))) (summable_flip U))

private theorem coeff_flip (U : EndpointAlg q) (n : ℤ) :
    coeff (flip U) n = conj (coeff U (-n)) := by
  rw [flip, coeff_ofEndpoint, endpoint_packEnd]

private theorem norm_flip (U : EndpointAlg q) : ‖flip U‖ = ‖U‖ := by
  rw [norm_eq_coeff, norm_eq_coeff U]
  congr 2
  rw [← (Equiv.neg ℤ).tsum_eq (fun n => (stripBracket n ^ q * ‖coeff U n‖) ^ 2)]
  simp only [coeff_flip, Equiv.neg_apply, bracket_neg, Complex.norm_conj]

def conjugate (q : ℕ) [NeZero q] : EndpointAlg q →L[ℝ] EndpointAlg q :=
  LinearMap.mkContinuous
    { toFun := flip
      map_add' := by
        intro U V
        apply ext
        intro n
        simp only [coeff_flip, coeff_add, map_add]
      map_smul' := by
        intro c U
        apply ext
        intro n
        simp only [RingHom.id_apply, coeff_flip, coeff_real_smul, Complex.real_smul,
          map_mul, Complex.conj_ofReal] }
    1 (fun U => by
      change ‖flip U‖ ≤ _
      rw [norm_flip, one_mul])

theorem coeff_conjugate (U : EndpointAlg q) (n : ℤ) :
    coeff (conjugate q U) n = conj (coeff U (-n)) :=
  coeff_flip U n

theorem norm_conjugate (U : EndpointAlg q) : ‖conjugate q U‖ = ‖U‖ :=
  norm_flip U

theorem conjugate_conjugate (U : EndpointAlg q) : conjugate q (conjugate q U) = U := by
  apply ext
  intro n
  simp only [coeff_conjugate, neg_neg, starRingEnd_self_apply]

theorem conjugate_mode (q : ℕ) [NeZero q] (n : ℤ) (z : ℂ) :
    conjugate q (mode q n z) = mode q (-n) (conj z) := by
  apply ext
  intro k
  rw [coeff_conjugate, coeff_mode, coeff_mode]
  by_cases h : k = -n
  · simp [h]
  · simp [h, show -k ≠ n by omega]

theorem conjugate_phase (n : ℤ) (θ : ℝ) : conj (phase n θ) = phase (-n) θ := by
  rw [phase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, phase]
  simp only [Int.cast_neg, neg_mul, Complex.ofReal_neg, mul_neg]

theorem eval_conjugate (q : ℕ) [NeZero q] (θ : ℝ) (U : EndpointAlg q) :
    eval q θ (conjugate q U) = conj (eval q θ U) := by
  rw [eval_apply, eval_apply, Complex.conj_tsum]
  rw [← (Equiv.neg ℤ).tsum_eq (fun n => conj (coeff U n * phase n θ))]
  simp only [coeff_conjugate, Equiv.neg_apply, map_mul, conjugate_phase, neg_neg]

/-! ### Laurent traces on the closed real cylinder -/

private theorem exponential_bound {T x : ℝ} (hx : x ∈ Icc 0 T) (n : ℤ) :
    Real.exp ((n : ℝ) * x) ≤ Real.sqrt (1 + Real.exp ((n : ℝ) * T) ^ 2) := by
  by_cases h : 0 ≤ (n : ℝ)
  · apply (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 h)).trans
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
  · have hi : Real.exp ((n : ℝ) * x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hx.1)
    exact hi.trans (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (Real.exp ((n : ℝ) * T))]))

private def traced (q : ℕ) (T x : ℝ) (g : StripEndpoint) (n : ℤ) : ℂ :=
  Real.exp ((n : ℝ) * x) • shapeCoeff T q g n

private theorem traced_bound (q : ℕ) {T x : ℝ} (hx : x ∈ Icc 0 T) (g : StripEndpoint) :
    Summable (fun n => (stripBracket n ^ q * ‖traced q T x g n‖) ^ 2) ∧
      Real.sqrt (∑' n, (stripBracket n ^ q * ‖traced q T x g n‖) ^ 2) ≤ ‖g‖ := by
  have hs := shapeCoeff_data T q g
  unfold shapeData at hs
  have hle : ∀ n, (stripBracket n ^ q * ‖traced q T x g n‖) ^ 2 ≤
      (shapeWeight T q n * ‖shapeCoeff T q g n‖) ^ 2 := by
    intro n
    rw [traced, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc, shapeWeight]
    have hb := pow_nonneg (stripBracket_nonneg n) q
    apply pow_le_pow_left₀ (mul_nonneg (mul_nonneg hb (Real.exp_pos _).le) (norm_nonneg _))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (exponential_bound hx n) hb)
      (norm_nonneg _)
  have hsum := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hle hs
  exact ⟨hsum, (Real.sqrt_le_sqrt (hsum.tsum_le_tsum hle hs)).trans_eq (shapeCoeff_size T q g)⟩

private def traceEnd (q : ℕ) {T x : ℝ} (hx : x ∈ Icc 0 T) : StripEndpoint →L[ℂ] StripEndpoint := by
  let L : StripEndpoint →ₗ[ℂ] StripEndpoint :=
    { toFun := fun g => packEnd q (traced_bound q hx g).1
      map_add' := by
        intro g h
        apply endpoint_ext q
        intro n
        simp only [endpoint_add, endpoint_packEnd, traced, shapeCoeff_add, smul_add]
      map_smul' := by
        intro c g
        apply endpoint_ext q
        intro n
        simp only [RingHom.id_apply, endpoint_smul, endpoint_packEnd, traced, shapeCoeff_smul]
        exact smul_comm _ c _ }
  refine L.mkContinuous 1 (fun g => ?_)
  change ‖packEnd q (traced_bound q hx g).1‖ ≤ _
  rw [← endpoint_norm q, endpoint_packEnd, one_mul]
  exact (traced_bound q hx g).2

/-- The trace only uses the branch `x ∈ [0,T]`. Outside that interval
the deformation is set to zero to keep a total map. -/
def laurentTrace (q : ℕ) [NeZero q] (T x : ℝ) : StripEndpoint →L[ℂ] EndpointAlg q :=
  if hx : x ∈ Icc 0 T then (ofEndpoint q).comp (traceEnd q hx) else 0

theorem coeff_laurentTrace (q : ℕ) [NeZero q] (T x : ℝ) (g : StripEndpoint) (n : ℤ)
    (hx : x ∈ Icc 0 T) :
    coeff (laurentTrace q T x g) n = Real.exp ((n : ℝ) * x) • shapeCoeff T q g n := by
  rw [laurentTrace, dif_pos hx, ContinuousLinearMap.comp_apply, coeff_ofEndpoint]
  exact congrFun (endpoint_packEnd q (traced_bound q hx g).1) n

theorem norm_laurentTrace (q : ℕ) [NeZero q] (T x : ℝ) (g : StripEndpoint) :
    ‖laurentTrace q T x g‖ ≤ factor q * ‖g‖ := by
  by_cases hx : x ∈ Icc 0 T
  · rw [norm_eq_coeff]
    simp only [coeff_laurentTrace q T x g _ hx]
    exact mul_le_mul_of_nonneg_left (traced_bound q hx g).2 (factor_pos q).le
  · rw [laurentTrace, dif_neg hx, zero_apply, norm_zero]
    exact mul_nonneg (factor_pos q).le (norm_nonneg _)

/-- The wall chart on the entire closed real cylinder. Both the physical
inner boundary and the remote evaluation contour use this definition. -/
def shape (q : ℕ) [NeZero q] (T x a : ℝ) (g : StripEndpoint) : EndpointAlg q :=
  mode q 1 ↑(a * Real.exp x) * (1 + laurentTrace q T x g)

theorem shape_zero (q : ℕ) [NeZero q] (T x a : ℝ) :
    shape q T x a 0 = mode q 1 ↑(a * Real.exp x) := by
  simp only [shape, map_zero, add_zero, mul_one]

theorem conjugate_shape_zero (q : ℕ) [NeZero q] (T x a : ℝ) :
    conjugate q (shape q T x a 0) = mode q (-1) ↑(a * Real.exp x) := by
  rw [shape_zero, conjugate_mode, Complex.conj_ofReal]

theorem shape_analyticAt (q : ℕ) [NeZero q] (T x a : ℝ) (g : StripEndpoint) :
    AnalyticAt ℝ (shape q T x a) g := by
  have ht := ((laurentTrace q T x).restrictScalars ℝ).analyticAt g
  exact analyticAt_mul (analyticAt_const (v := mode q 1 ↑(a * Real.exp x)))
    ((analyticAt_const (v := (1 : EndpointAlg q))).fun_add ht)

theorem conjugate_shape_analyticAt (q : ℕ) [NeZero q] (T x a : ℝ) (g : StripEndpoint) :
    AnalyticAt ℝ (fun u => conjugate q (shape q T x a u)) g :=
  ((conjugate q).analyticAt _).comp (shape_analyticAt q T x a g)

theorem norm_shape_sub_zero (q : ℕ) [NeZero q] (T x a : ℝ) (g : StripEndpoint) :
    ‖shape q T x a g - shape q T x a 0‖ ≤
      ‖mode q 1 ↑(a * Real.exp x)‖ * (factor q * ‖g‖) := by
  rw [shape_zero, shape, mul_add, mul_one, add_sub_cancel_left]
  exact (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (norm_laurentTrace q T x g) (norm_nonneg _))

theorem eval_laurentTrace (q : ℕ) [NeZero q] (T x : ℝ) (g : StripEndpoint) (θ : ℝ)
    (hx : x ∈ Icc 0 T) :
    eval q θ (laurentTrace q T x g) =
      WarpCylinder.jet (shapeCoeff T q g) 0 (WarpCylinder.coord x θ) := by
  rw [eval_apply, WarpCylinder.jet]
  apply tsum_congr
  intro n
  rw [coeff_laurentTrace q T x g n hx, Complex.real_smul, phase, WarpCylinder.mode,
    pow_zero, one_mul, WarpCylinder.coord, mul_add, Complex.exp_add,
    Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_intCast]
  ring_nf

theorem eval_shape (q : ℕ) [NeZero q] (T x a : ℝ) (g : StripEndpoint) (θ : ℝ)
    (hx : x ∈ Icc 0 T) :
    eval q θ (shape q T x a g) =
      WarpCylinder.P a (shapeCoeff T q g) (WarpCylinder.coord x θ) := by
  rw [shape, map_mul, map_add, map_one, eval_mode, eval_laurentTrace q T x g θ hx,
    WarpCylinder.P, WarpCylinder.coord, Complex.exp_add, phase,
    Int.cast_one, one_mul, Complex.ofReal_mul, Complex.ofReal_exp]
  simp only [mul_assoc]

theorem eval_conjugate_shape (q : ℕ) [NeZero q] (T x a : ℝ) (g : StripEndpoint) (θ : ℝ)
    (hx : x ∈ Icc 0 T) :
    eval q θ (conjugate q (shape q T x a g)) =
      conj (WarpCylinder.P a (shapeCoeff T q g) (WarpCylinder.coord x θ)) := by
  rw [eval_conjugate, eval_shape q T x a g θ hx]

end EndpointAlg
end FPW

end
