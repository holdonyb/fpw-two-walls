import FPW.Prelude
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# PI525 §2.2. Inverting the full angular single-layer system

The diagonal self-interaction A is an explicit isomorphism from densities to
traces. Only the mean output of the large off-diagonal interaction J is used.
The small remainder R may couple all angular modes. All constants in the
array estimates are for one fixed amplitude.
-/

open Filter
open scoped NNReal Topology

namespace FPW

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

section Inverse

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {A : X ≃L[𝕜] Y} {E : X →L[𝕜] Y} {δ : ℝ}

/-- The inverse and the first-order estimate have the same domain and target
as the inverse of the diagonal self-interaction. -/
structure LayerInverse (A : X ≃L[𝕜] Y) (E : X →L[𝕜] Y) (δ : ℝ)
    (B : Y →L[𝕜] X) : Prop where
  left_inv : ∀ x, B (A x + E x) = x
  right_inv : ∀ f, A (B f) + E (B f) = f
  norm_le : ‖B‖ ≤ ‖A.symm.toContinuousLinearMap‖ / (1 - δ)
  apply_le : ∀ f, ‖B f‖ ≤ ‖A.symm f‖ / (1 - δ)
  error_le : ∀ f, ‖B f - A.symm f‖ ≤ δ / (1 - δ) * ‖A.symm f‖

/-- A priori estimates for any solution, before constructing the inverse. -/
theorem layer_solution_bounds (hE : ‖A.symm.toContinuousLinearMap.comp E‖ ≤ δ)
    (hδ : δ < 1) {x : X} {f : Y} (hx : A x + E x = f) :
    ‖x‖ ≤ ‖A.symm f‖ / (1 - δ) ∧
    ‖x - A.symm f‖ ≤ δ / (1 - δ) * ‖A.symm f‖ := by
  have hA : x + A.symm (E x) = A.symm f := by
    rw [← hx, map_add, A.symm_apply_apply]
  have herr : ‖x - A.symm f‖ ≤ δ * ‖x‖ := by
    rw [← hA, ← sub_sub, sub_self, zero_sub, norm_neg]
    exact (A.symm.toContinuousLinearMap.comp E).le_of_opNorm_le hE x
  have hb : ‖x‖ ≤ ‖A.symm f‖ / (1 - δ) := by
    apply (le_div_iff₀ (sub_pos.mpr hδ)).mpr
    linarith only [herr, norm_le_norm_sub_add x (A.symm f)]
  refine ⟨hb, herr.trans ?_⟩
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hb ((norm_nonneg _).trans hE)

/-- Solve the preconditioned equation by contraction on the density space. -/
theorem layer_existsUnique [CompleteSpace X]
    (hE : ‖A.symm.toContinuousLinearMap.comp E‖ ≤ δ) (hδ : δ < 1) (f : Y) :
    ∃! x : X, A x + E x = f := by
  let H := A.symm.toContinuousLinearMap.comp E
  let F : X → X := fun x ↦ A.symm f - H x
  let q : ℝ≥0 := ⟨δ, (norm_nonneg _).trans hE⟩
  have hc : ContractingWith q F := by
    refine ⟨NNReal.coe_lt_coe.mp hδ, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (A.symm f - H x) (A.symm f - H y) ≤ δ * dist x y
    rw [dist_sub_left, dist_eq_norm, dist_eq_norm, ← map_sub]
    exact H.le_of_opNorm_le hE _
  have hiff (x : X) : A x + E x = f ↔ Function.IsFixedPt F x := by
    change A x + E x = f ↔ A.symm f - A.symm (E x) = x
    rw [sub_eq_iff_eq_add]
    constructor
    · intro h
      rw [← h, map_add, A.symm_apply_apply]
    · intro h
      apply A.symm.injective
      rw [map_add, A.symm_apply_apply, h]
  exact ⟨hc.fixedPoint F, (hiff _).mpr hc.fixedPoint_isFixedPt,
    fun x hx ↦ hc.fixedPoint_unique ((hiff x).mp hx)⟩

/-- The complete system admits a bounded linear inverse, including both
directions of the inverse identity and an explicit relative remainder. -/
theorem layer_inverse [CompleteSpace X] [CompleteSpace Y]
    (hE : ‖A.symm.toContinuousLinearMap.comp E‖ ≤ δ) (hδ : δ < 1) :
    ∃ B : Y →L[𝕜] X, LayerInverse A E δ B := by
  let T := A.toContinuousLinearMap + E
  have hinj : Function.Injective T := by
    intro x y h
    exact (layer_existsUnique hE hδ (T y)).unique h rfl
  have hsur : Function.Surjective T := fun f ↦ (layer_existsUnique hE hδ f).exists
  let U := ContinuousLinearEquiv.ofBijective T
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsur)
  have hU : U.toContinuousLinearMap = T :=
    ContinuousLinearEquiv.coe_ofBijective _ _ _
  let B := U.symm.toContinuousLinearMap
  have hl (x : X) : B (A x + E x) = x := by
    change U.symm (T x) = x
    rw [← hU]
    exact U.symm_apply_apply x
  have hr (f : Y) : A (B f) + E (B f) = f := by
    change T (U.symm f) = f
    rw [← hU]
    exact U.apply_symm_apply f
  have hb (f : Y) := layer_solution_bounds hE hδ (hr f)
  refine ⟨B, hl, hr, ?_, fun f ↦ (hb f).1, fun f ↦ (hb f).2⟩
  apply B.opNorm_le_bound (div_nonneg (norm_nonneg _) (sub_pos.mpr hδ).le)
  intro f
  rw [div_mul_eq_mul_div]
  exact (hb f).1.trans (div_le_div_of_nonneg_right
    (A.symm.toContinuousLinearMap.le_opNorm f) (sub_pos.mpr hδ).le)

end Inverse

/-- Explicit preconditioned error for a fixed amplitude. -/
noncomputable def layerDelta (a b d u c : ℝ) (N : ℕ) : ℝ :=
  a * d * (N : ℝ) ^ (-(1 / 6 : ℝ)) +
    (a + b) * (u * ((N : ℝ) * Real.exp (-c * Real.sqrt (N : ℝ))))

theorem layerDelta_tendsto {a b d u c : ℝ} (hc : 0 < c) :
    Tendsto (layerDelta a b d u c) atTop (𝓝 0) := by
  have hpow : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 6 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 1 / 6)).comp
      tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hexp : Tendsto (fun N : ℕ ↦ (N : ℝ) * Real.exp (-c * Real.sqrt (N : ℝ)))
      atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 c hc).comp hs
    simpa only [Function.comp_def, Real.rpow_two, Real.sq_sqrt (Nat.cast_nonneg _)] using h
  unfold layerDelta
  simpa only [mul_zero, add_zero] using
    (hpow.const_mul (a * d)).add ((hexp.const_mul u).const_mul (a + b))

section Blocks

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- The mean output identity suffices. No norm bound on the projection itself
is required. The exponentially small remainder may have arbitrary output. -/
structure LayerBounds (A : X ≃L[𝕜] Y) (P : Y →L[𝕜] Y) (J R : X →L[𝕜] Y)
    (a b d u c : ℝ) (N : ℕ) : Prop where
  mean : ‖A.symm.toContinuousLinearMap.comp P‖ ≤ a / Real.sqrt (N : ℝ)
  rest : ‖A.symm.toContinuousLinearMap.comp (ContinuousLinearMap.id 𝕜 Y - P)‖ ≤ b
  output : P.comp J = J
  interaction : ‖J‖ ≤ d * (N : ℝ) ^ (1 / 3 : ℝ)
  remainder : ‖R‖ ≤ u * ((N : ℝ) * Real.exp (-c * Real.sqrt (N : ℝ)))

theorem LayerBounds.self_norm {A : X ≃L[𝕜] Y} {P : Y →L[𝕜] Y} {J R : X →L[𝕜] Y}
    {a b d u c : ℝ} {N : ℕ} (hb : LayerBounds A P J R a b d u c N)
    (ha : 0 ≤ a) (hN : 0 < N) : ‖A.symm.toContinuousLinearMap‖ ≤ a + b := by
  let S := A.symm.toContinuousLinearMap
  have heq : S.comp P + S.comp (ContinuousLinearMap.id 𝕜 Y - P) = S := by
    rw [← ContinuousLinearMap.comp_add, add_sub_cancel, ContinuousLinearMap.comp_id]
  calc
    ‖S‖ = ‖S.comp P + S.comp (ContinuousLinearMap.id 𝕜 Y - P)‖ := by rw [heq]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (hb.mean.trans
      (div_le_self ha (Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hN)))) hb.rest)

theorem layer_preconditioned_bound {A : X ≃L[𝕜] Y} {P : Y →L[𝕜] Y} {J R : X →L[𝕜] Y}
    {a b d u c : ℝ} {N : ℕ} (ha : 0 ≤ a) (hN : 0 < N)
    (hb : LayerBounds A P J R a b d u c N) :
    ‖A.symm.toContinuousLinearMap.comp (J + R)‖ ≤ layerDelta a b d u c N := by
  let S := A.symm.toContinuousLinearMap
  have hS : ‖S‖ ≤ a + b := hb.self_norm ha hN
  have hJ : ‖S.comp J‖ ≤ a * d * (N : ℝ) ^ (-(1 / 6 : ℝ)) := by
    calc
      ‖S.comp J‖ = ‖(S.comp P).comp J‖ := by
        rw [ContinuousLinearMap.comp_assoc, hb.output]
      _ ≤ a / Real.sqrt (N : ℝ) * (d * (N : ℝ) ^ (1 / 3 : ℝ)) :=
        ((S.comp P).opNorm_comp_le J).trans
          (mul_le_mul hb.mean hb.interaction (norm_nonneg _) ((norm_nonneg _).trans hb.mean))
      _ = a * d * ((N : ℝ) ^ (1 / 3 : ℝ) / Real.sqrt (N : ℝ)) := by ring
      _ = _ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_sub (by positivity : (0 : ℝ) < N),
          show (1 / 3 : ℝ) - 1 / 2 = -(1 / 6) by ring]
  have hR := (S.opNorm_comp_le R).trans
    (mul_le_mul hS hb.remainder (norm_nonneg _) ((norm_nonneg _).trans hS))
  rw [ContinuousLinearMap.comp_add]
  exact (norm_add_le _ _).trans (add_le_add hJ hR)

/-- Separate the error of replacing the true boundary data f by centre values g
from the Neumann error on the constant modes. -/
theorem layer_density_bounds {A : X ≃L[𝕜] Y} {P : Y →L[𝕜] Y} {J R : X →L[𝕜] Y}
    {B : Y →L[𝕜] X} {a b d u c : ℝ} {N : ℕ} (ha : 0 ≤ a) (hN : 0 < N)
    (hb : LayerBounds A P J R a b d u c N)
    (hB : LayerInverse A (J + R) (layerDelta a b d u c N) B)
    (hδ : layerDelta a b d u c N < 1 / 2) (f g : Y) (hg : P g = g) :
    ‖B f‖ ≤ 2 * ((a + b) * ‖f - g‖) + 2 * (a / Real.sqrt (N : ℝ) * ‖g‖) ∧
    ‖B f - A.symm g‖ ≤ 2 * ((a + b) * ‖f - g‖) +
      2 * layerDelta a b d u c N * (a / Real.sqrt (N : ℝ) * ‖g‖) := by
  let δ := layerDelta a b d u c N
  have hd : 0 ≤ δ := (norm_nonneg _).trans (layer_preconditioned_bound ha hN hb)
  have hinv : 1 / (1 - δ) ≤ 2 := by
    change δ < 1 / 2 at hδ
    apply (div_le_iff₀ (show 0 < 1 - δ by linarith only [hδ])).mpr
    linarith only [hδ]
  have hdiv (x : ℝ) (hx : 0 ≤ x) : x / (1 - δ) ≤ 2 * x := by
    rw [show x / (1 - δ) = 1 / (1 - δ) * x by ring]
    exact mul_le_mul_of_nonneg_right hinv hx
  have hmain : ‖A.symm g‖ ≤ a / Real.sqrt (N : ℝ) * ‖g‖ := by
    have hm := (A.symm.toContinuousLinearMap.comp P).le_of_opNorm_le hb.mean g
    rw [ContinuousLinearMap.comp_apply, hg] at hm
    exact hm
  have haux (y : Y) : ‖B y‖ ≤ 2 * ‖A.symm y‖ :=
    (hB.apply_le y).trans (hdiv _ (norm_nonneg _))
  have hrem : ‖B f - B g‖ ≤ 2 * ((a + b) * ‖f - g‖) := by
    rw [← map_sub]
    exact (haux _).trans (mul_le_mul_of_nonneg_left
      (A.symm.toContinuousLinearMap.le_of_opNorm_le (hb.self_norm ha hN) _) zero_le_two)
  constructor
  · exact (norm_le_norm_sub_add (B f) (B g)).trans
      (add_le_add hrem ((haux g).trans (mul_le_mul_of_nonneg_left hmain zero_le_two)))
  · rw [← dist_eq_norm]
    apply (dist_triangle (B f) (B g) (A.symm g)).trans
    rw [dist_eq_norm, dist_eq_norm]
    exact add_le_add hrem ((hB.error_le g).trans
      (mul_le_mul (hdiv δ hd) hmain (norm_nonneg _) (mul_nonneg zero_le_two hd)))

end Blocks

section Arrays

variable {X Y : ℕ → Type*}
  [∀ N, NormedAddCommGroup (X N)] [∀ N, NormedSpace 𝕜 (X N)]
  [∀ N, NormedAddCommGroup (Y N)] [∀ N, NormedSpace 𝕜 (Y N)]
  {A : (N : ℕ) → X N ≃L[𝕜] Y N} {P : (N : ℕ) → Y N →L[𝕜] Y N}
  {J R : (N : ℕ) → X N →L[𝕜] Y N} {a b d u c : ℝ}
  (ha : 0 ≤ a) (hc : 0 < c)
  (hb : ∀ᶠ N in atTop, LayerBounds (A N) (P N) (J N) (R N) a b d u c N)

include ha hc hb

/-- The actual preconditioned operator norms tend to zero. -/
theorem layer_preconditioned_tendsto :
    Tendsto (fun N ↦ ‖(A N).symm.toContinuousLinearMap.comp (J N + R N)‖)
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (layerDelta_tendsto (a := a) (b := b) (d := d) (u := u) hc)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hb, eventually_gt_atTop (0 : ℕ)] with N hN hp
  exact layer_preconditioned_bound ha hp hN

/-- Every sufficiently large finite array has a bounded inverse with the
explicit error estimate. The density and trace spaces may vary with N. -/
theorem layer_eventually_inverse [∀ N, CompleteSpace (X N)] [∀ N, CompleteSpace (Y N)] :
    ∀ᶠ N in atTop, layerDelta a b d u c N < 1 / 2 ∧
      ∃ B : Y N →L[𝕜] X N,
        LayerInverse (A N) (J N + R N) (layerDelta a b d u c N) B := by
  have hlim := layerDelta_tendsto (a := a) (b := b) (d := d) (u := u) hc
  filter_upwards [hb, eventually_gt_atTop (0 : ℕ),
    hlim.eventually_lt_const (show (0 : ℝ) < 1 / 2 by positivity)] with N hN hp hδ
  exact ⟨hδ, layer_inverse (layer_preconditioned_bound ha hp hN) (by linarith only [hδ])⟩

end Arrays

end FPW
