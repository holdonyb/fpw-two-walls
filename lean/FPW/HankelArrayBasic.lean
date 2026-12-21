import FPW.HankelPhysical
import FPW.CircleSelf
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# The diagonal blocks and the angular projections of the microdisc array

Both arrays use finite ℓ², without changing the per-disc function spaces.
Dividing their norms by √N yields the physical root-mean-square norm.
-/

open Filter Complex
open scoped Real Topology

noncomputable section
namespace FPW.HankelArray
open CircleSelf

abbrev Family (Z : Type*) (N : ℕ) := PiLp 2 (fun _ : Fin N ↦ Z)
abbrev Densities (N : ℕ) := Family Density N
abbrev Traces (N : ℕ) := Family Trace N

section Norms

variable {N : ℕ} {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]

theorem rms (x : Family X N) :
    ‖x‖ / Real.sqrt (N : ℝ) = Real.sqrt ((∑ i, ‖x i‖ ^ 2) / (N : ℝ)) := by
  rw [PiLp.norm_eq_of_L2, Real.sqrt_div (by positivity)]

theorem norm_of_pointwise (x : Family X N) (y : Family Y N) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, ‖y i‖ ≤ C * ‖x i‖) : ‖y‖ ≤ C * ‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h i) 2

theorem norm_of_uniform (x : Family X N) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, ‖x i‖ ≤ C) : ‖x‖ ≤ Real.sqrt (N : ℝ) * C := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), PiLp.norm_sq_eq_of_L2]
  have hh := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (h i) 2)
  simpa using hh

theorem sum_norm_le (x : Family X N) :
    ∑ i, ‖x i‖ ≤ Real.sqrt (N : ℝ) * ‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), PiLp.norm_sq_eq_of_L2]
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin N ↦ (1 : ℝ)) (fun i ↦ ‖x i‖)

variable [NormedSpace ℂ X] [NormedSpace ℂ Y]

def bundle {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (rows : Fin N → X →L[ℂ] Z) : X →L[ℂ] Family Z N :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin N ↦ Z)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi rows)

def blocks (T : Fin N → Fin N → X →L[ℂ] Y) : Family X N →L[ℂ] Family Y N :=
  bundle fun i ↦ ∑ j, (T i j).comp (PiLp.proj 2 (fun _ : Fin N ↦ X) j)

theorem blocks_apply (T : Fin N → Fin N → X →L[ℂ] Y) (x : Family X N) (i : Fin N) :
    blocks T x i = ∑ j, T i j (x j) := by
  change (∑ j, (T i j).comp (PiLp.proj 2 (fun _ : Fin N ↦ X) j)) x = _
  rw [sum_apply]
  rfl

/-- The norm of N² blocks of norm at most ε costs N ε, not N² ε. -/
theorem blocks_norm_le (T : Fin N → Fin N → X →L[ℂ] Y) {ε : ℝ} (hε : 0 ≤ ε)
    (hT : ∀ i j, ‖T i j‖ ≤ ε) : ‖blocks T‖ ≤ (N : ℝ) * ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have hrow (i : Fin N) : ‖blocks T x i‖ ≤ ε * (Real.sqrt (N : ℝ) * ‖x‖) := by
    rw [blocks_apply]
    apply (norm_sum_le _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (sum_norm_le x) hε)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ (T i j).le_of_opNorm_le (hT i j) _
  apply (norm_of_uniform _ (by positivity) hrow).trans
  apply le_of_eq
  calc
    _ = Real.sqrt (N : ℝ) ^ 2 * ε * ‖x‖ := by ring
    _ = _ := by rw [Real.sq_sqrt (by positivity)]

end Norms

def scale : ℂ := hankelLogFactor / Hankel.beta

theorem scale_ne : scale ≠ 0 := div_ne_zero hankelLogFactor_ne Hankel.beta_ne

theorem scale_raw (r : ℝ) : scale * Hankel.raw r = physicalH0 r := by
  rw [scale, physicalH0_eq_raw, physicalScale_eq]

def meanBound (M : ℝ) := meanScale M scale
def restBound : ℝ := 4 / (‖scale‖ * ‖Hankel.beta‖)

theorem meanBound_nonneg {M : ℝ} (hM : 0 < M) : 0 ≤ meanBound M := by
  unfold meanBound meanScale
  positivity

theorem restBound_nonneg : 0 ≤ restBound := by unfold restBound; positivity

variable {M : ℝ} {N : ℕ}

def GoodArray (M : ℝ) (N : ℕ) := ∀ j : Fin N, Good (microRadius M j)

def diagonal (h : GoodArray M N) : Densities N ≃L[ℂ] Traces N :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin N ↦ Density)).trans
    ((ContinuousLinearEquiv.piCongrRight (fun i ↦ scaledEquiv scale scale_ne (h i))).trans
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin N ↦ Trace)).symm)

theorem diagonal_apply (h : GoodArray M N) (x : Densities N) (i : Fin N) :
    diagonal h x i = scaledEquiv scale scale_ne (h i) (x i) := rfl

theorem diagonal_symm_apply (h : GoodArray M N) (y : Traces N) (i : Fin N) :
    (diagonal h).symm y i = (scaledEquiv scale scale_ne (h i)).symm (y i) := rfl

def projection (N : ℕ) : Traces N →L[ℂ] Traces N :=
  bundle fun i ↦ ((ContinuousLinearMap.fst ℂ ℂ logCircleTraces).prod
    (0 : Trace →L[ℂ] logCircleTraces)).comp (PiLp.proj 2 (fun _ : Fin N ↦ Trace) i)

theorem projection_apply (y : Traces N) (i : Fin N) :
    projection N y i = ((y i).1, 0) := rfl

theorem rest_apply (y : Traces N) (i : Fin N) :
    (ContinuousLinearMap.id ℂ (Traces N) - projection N) y i = (0, (y i).2) := by
  change y i - ((y i).1, 0) = _
  apply Prod.ext <;> simp

theorem diagonal_mean (hM : 0 < M) (h : GoodArray M N) :
    ‖(diagonal h).symm.toContinuousLinearMap.comp (projection N)‖ ≤
      meanBound M / Real.sqrt (N : ℝ) := by
  have hc := div_nonneg (meanBound_nonneg hM) (Real.sqrt_nonneg (N : ℝ))
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro y
  apply norm_of_pointwise y _ hc
  intro i
  change ‖(diagonal h).symm (projection N y) i‖ ≤ _
  rw [diagonal_symm_apply, projection_apply, Prod.norm_def]
  apply max_le
  · exact (scaledEquiv_symm_mean_micro scale scale_ne hM i (h i) ((y i).1, 0)).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le (y i)) hc)
  · apply (scaledEquiv_symm_rest scale scale_ne (h i) ((y i).1, 0)).trans
    rw [norm_zero, mul_zero]
    exact mul_nonneg hc (norm_nonneg _)

theorem diagonal_rest (h : GoodArray M N) :
    ‖(diagonal h).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.id ℂ (Traces N) - projection N)‖ ≤ restBound := by
  apply ContinuousLinearMap.opNorm_le_bound _ restBound_nonneg
  intro y
  apply norm_of_pointwise y _ restBound_nonneg
  intro i
  change ‖(diagonal h).symm ((ContinuousLinearMap.id ℂ (Traces N) - projection N) y) i‖ ≤ _
  rw [diagonal_symm_apply, rest_apply, Prod.norm_def]
  apply max_le
  · rw [scaledEquiv_symm_mean, mul_zero, norm_zero]
    exact mul_nonneg restBound_nonneg (norm_nonneg _)
  · exact (scaledEquiv_symm_rest scale scale_ne (h i) (0, (y i).2)).trans
      (mul_le_mul_of_nonneg_left (norm_snd_le (y i)) restBound_nonneg)

end FPW.HankelArray
