import FPW.HankelArrayRing
import FPW.CrossDisk

/-!
# Exact inverse of the physical microdisc array

All off-diagonal blocks, including their nonconstant angular modes, are
retained. The operator returned by response includes the negative sign for
Dirichlet scattering. Its mean estimate holds for arbitrary trace input.
-/

open Filter Complex
open scoped Real Topology

noncomputable section
namespace FPW.HankelArray
open CircleSelf

variable {M : ℝ} {N : ℕ}

def decay (M : ℝ) := π * Real.sqrt 5 / (6 * M)
def remainder (M : ℝ) (N : ℕ) : Densities N →L[ℂ] Traces N :=
  blocks (CrossDisk.R M)

def offDiagonal (M : ℝ) (N : ℕ) := interaction N + remainder M N

def delta (M : ℝ) (N : ℕ) :=
  layerDelta (meanBound M) restBound physicalRingConstant CrossDisk.C (decay M) N

def totalBound (M : ℝ) := 2 * (meanBound M + restBound)
def meanResponseBound (M : ℝ) := 2 * meanBound M * (1 + totalBound M)

theorem totalBound_nonneg (hM : 0 < M) : 0 ≤ totalBound M :=
  mul_nonneg zero_le_two (add_nonneg (meanBound_nonneg hM) restBound_nonneg)

theorem meanResponseBound_nonneg (hM : 0 < M) : 0 ≤ meanResponseBound M :=
  mul_nonneg (mul_nonneg zero_le_two (meanBound_nonneg hM))
    (add_nonneg zero_le_one (totalBound_nonneg hM))

def SmallArray (M : ℝ) (N : ℕ) := ∀ j : Fin N, microRadius M j < 1 / 4

theorem decay_pos (hM : 0 < M) : 0 < decay M := by unfold decay; positivity

theorem remainder_bound (hM : 0 < M) (hs : SmallArray M N) :
    ‖remainder M N‖ ≤ CrossDisk.C * ((N : ℝ) * Real.exp (-decay M * Real.sqrt (N : ℝ))) := by
  apply (blocks_norm_le (CrossDisk.R M)
    (mul_nonneg CrossDisk.C_pos.le (Real.exp_pos _).le) (CrossDisk.R_exp_bound hM hs)).trans
  unfold decay
  exact le_of_eq (by ring)

theorem array_bounds (hM : 0 < M) (hN : 0 < N) (h : GoodArray M N) (hs : SmallArray M N) :
    LayerBounds (𝕜 := ℂ) (X := Densities N) (Y := Traces N)
      (diagonal h) (projection N) (interaction N) (remainder M N)
      (meanBound M) restBound physicalRingConstant CrossDisk.C (decay M) N := by
  letI : NeZero N := ⟨hN.ne'⟩
  exact ⟨diagonal_mean hM h, diagonal_rest h, projection_interaction N,
    interaction_norm N, remainder_bound hM hs⟩

theorem delta_tendsto (hM : 0 < M) : Tendsto (delta M) atTop (𝓝 0) :=
  layerDelta_tendsto (decay_pos hM)

theorem remainder_tendsto (hM : 0 < M) :
    Tendsto (fun N : ℕ ↦ ‖remainder M N‖) atTop (𝓝 0) := by
  have ht : Tendsto (fun N : ℕ ↦ CrossDisk.C *
      ((N : ℝ) * Real.exp (-decay M * Real.sqrt (N : ℝ)))) atTop (𝓝 0) := by
    have h := layerDelta_tendsto (a := 0) (b := 1) (d := 0) (u := CrossDisk.C) (decay_pos hM)
    unfold layerDelta at h
    simpa only [zero_mul, zero_add, one_mul] using h
  refine squeeze_zero' (Eventually.of_forall fun N ↦ norm_nonneg (remainder M N)) ?_ ht
  filter_upwards [eventually_microRadius_lt hM (show (0 : ℝ) < 1 / 4 by positivity)] with N hs
  exact remainder_bound hM hs

/-- These checks all hold eventually for each fixed positive M. -/
structure Ready (M : ℝ) (N : ℕ) : Prop where
  pos : 0 < M
  count : 0 < N
  good : GoodArray M N
  small : SmallArray M N
  perturb : delta M N < 1 / 2
  residual : ‖remainder M N‖ ≤ 1

theorem eventually_ready (hM : 0 < M) : ∀ᶠ N : ℕ in atTop, Ready M N := by
  filter_upwards [eventually_gt_atTop (0 : ℕ), eventually_good hM,
    eventually_microRadius_lt hM (show (0 : ℝ) < 1 / 4 by positivity),
    (delta_tendsto hM).eventually_lt_const (show (0 : ℝ) < 1 / 2 by positivity),
    (remainder_tendsto hM).eventually_lt_const zero_lt_one] with N hN hg hs hδ hr
  exact ⟨hM, hN, hg, hs, hδ, hr.le⟩

private theorem assemble_inverse {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    {A : X ≃L[ℂ] Y} {P : Y →L[ℂ] Y} {J R : X →L[ℂ] Y}
    {a b d u c : ℝ} (ha : 0 ≤ a) (hn : 0 < N)
    (hb : LayerBounds A P J R a b d u c N) (hd : layerDelta a b d u c N < 1 / 2) :
    ∃ B : Y →L[ℂ] X, LayerInverse A (J + R) (layerDelta a b d u c N) B :=
  layer_inverse (layer_preconditioned_bound ha hn hb) (hd.trans (by norm_num : (1 : ℝ) / 2 < 1))

private theorem densities_complete (N : ℕ) : CompleteSpace (Densities N) := inferInstance
private theorem traces_complete (N : ℕ) : CompleteSpace (Traces N) := inferInstance

theorem Ready.exists_inverse (h : Ready M N) :
    ∃ B : Traces N →L[ℂ] Densities N,
      LayerInverse (𝕜 := ℂ) (X := Densities N) (Y := Traces N)
        (diagonal h.good) (offDiagonal M N) (delta M N) B := by
  letI := densities_complete N
  letI := traces_complete N
  exact assemble_inverse (X := Densities N) (Y := Traces N) (meanBound_nonneg h.pos) h.count
    (array_bounds h.pos h.count h.good h.small) h.perturb

/-- Used only with a proof of Ready. The zero branch makes the family total
on all natural numbers without asserting invertibility at small sizes. -/
def inverse (M : ℝ) (N : ℕ) : Traces N →L[ℂ] Densities N := by
  classical
  exact if h : Ready M N then h.exists_inverse.choose else 0

theorem Ready.certificate (h : Ready M N) :
    LayerInverse (𝕜 := ℂ) (X := Densities N) (Y := Traces N)
      (diagonal h.good) (offDiagonal M N) (delta M N) (inverse M N) := by
  unfold inverse
  rw [dif_pos h]
  exact h.exists_inverse.choose_spec

def response (M : ℝ) (N : ℕ) : Traces N →L[ℂ] Densities N := -inverse M N

theorem response_eq (h : Ready M N) (y : Traces N) :
    diagonal h.good (response M N y) + offDiagonal M N (response M N y) = -y := by
  change diagonal h.good (-(inverse M N y)) + offDiagonal M N (-(inverse M N y)) = _
  rw [map_neg, map_neg, ← neg_add, h.certificate.right_inv]

theorem response_unique (h : Ready M N) {x : Densities N} {y : Traces N}
    (he : diagonal h.good x + offDiagonal M N x = -y) : x = response M N y := by
  have hu := h.certificate.left_inv x
  rw [he, map_neg] at hu
  exact hu.symm

theorem inverse_norm (h : Ready M N) : ‖inverse M N‖ ≤ totalBound M := by
  have ha := meanBound_nonneg h.pos
  have hb := array_bounds h.pos h.count h.good h.small
  have hδ := h.perturb
  have ht : 1 / (1 - delta M N) ≤ 2 := by
    apply (div_le_iff₀ (by linarith only [hδ])).mpr
    linarith only [hδ]
  apply h.certificate.norm_le.trans
  rw [show ‖(diagonal h.good).symm.toContinuousLinearMap‖ / (1 - delta M N) =
      1 / (1 - delta M N) * ‖(diagonal h.good).symm.toContinuousLinearMap‖ by ring]
  exact mul_le_mul ht (hb.self_norm ha h.count)
    (diagonal h.good).symm.toContinuousLinearMap.opNorm_nonneg zero_le_two

theorem response_bound (h : Ready M N) (y : Traces N) :
    ‖response M N y‖ ≤ totalBound M * ‖y‖ := by
  change ‖-(inverse M N y)‖ ≤ _
  rw [norm_neg]
  exact (inverse M N).le_of_opNorm_le (inverse_norm h) y

/-- The large piece acts on the mean only. Its contribution can be absorbed
without applying the full inverse norm to the growing ring matrix. -/
theorem inverse_mean_bound (h : Ready M N) (y : Traces N) :
    ‖densityMean N (inverse M N y)‖ ≤ meanResponseBound M / Real.sqrt (N : ℝ) * ‖y‖ := by
  let A := diagonal h.good
  let x := inverse M N y
  let S := A.symm.toContinuousLinearMap
  have hs : ‖S.comp (interaction N)‖ ≤ 1 / 2 := by
    have hb := array_bounds h.pos h.count h.good h.small
    have hzero : LayerBounds (𝕜 := ℂ) (X := Densities N) (Y := Traces N)
        A (projection N) (interaction N) 0
        (meanBound M) restBound physicalRingConstant CrossDisk.C (decay M) N :=
      ⟨hb.mean, hb.rest, hb.output, hb.interaction, by
        exact le_trans (le_of_eq ContinuousLinearMap.opNorm_zero)
          ((remainder M N).opNorm_nonneg.trans hb.remainder)⟩
    have hi := layer_preconditioned_bound (meanBound_nonneg h.pos) h.count hzero
    rw [add_zero] at hi
    exact hi.trans h.perturb.le
  have hx : A x + (interaction N x + remainder M N x) = y := h.certificate.right_inv y
  have he : x = A.symm (y - remainder M N x - interaction N x) := by
    apply A.injective
    rw [A.apply_symm_apply]
    exact (eq_sub_iff_add_eq).mpr ((eq_sub_iff_add_eq).mpr (by rw [add_assoc]; exact hx))
  have hp : densityMean N x = (S.comp (projection N)) (y - remainder M N x) -
      (S.comp (interaction N)) (densityMean N x) := by
    have hm : projection N (interaction N x) = interaction N x :=
      DFunLike.congr_fun (projection_interaction N) x
    have he' := congrArg (densityMean N) he
    change densityMean N x =
      densityMean N ((diagonal h.good).symm (y - remainder M N x - interaction N x)) at he'
    rw [densityMean_diagonal, map_sub, hm, map_sub] at he'
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, interaction_mean]
    exact he'
  have hrest : ‖y - remainder M N x‖ ≤ (1 + totalBound M) * ‖y‖ := by
    apply (norm_sub_le _ _).trans
    rw [add_mul, one_mul]
    apply add_le_add le_rfl
    have hu := (remainder M N).le_of_opNorm_le h.residual x
    rw [one_mul] at hu
    exact hu.trans ((inverse M N).le_of_opNorm_le (inverse_norm h) y)
  have hmain := ((S.comp (projection N)).le_of_opNorm_le (diagonal_mean h.pos h.good)
    (y - remainder M N x)).trans (mul_le_mul_of_nonneg_left hrest
      (div_nonneg (meanBound_nonneg h.pos) (Real.sqrt_nonneg _)))
  have hminor := (S.comp (interaction N)).le_of_opNorm_le hs (densityMean N x)
  have hall := (norm_sub_le ((S.comp (projection N)) (y - remainder M N x))
    ((S.comp (interaction N)) (densityMean N x))).trans (add_le_add hmain hminor)
  rw [← hp] at hall
  change ‖densityMean N x‖ ≤ _
  calc
    _ ≤ 2 * (meanBound M / Real.sqrt (N : ℝ) * ((1 + totalBound M) * ‖y‖)) := by
      linarith only [hall]
    _ = _ := by unfold meanResponseBound; ring

theorem response_mean_bound (h : Ready M N) (y : Traces N) :
    Real.sqrt (∑ j, ‖(response M N y j).1‖ ^ 2) ≤
      meanResponseBound M / Real.sqrt (N : ℝ) * ‖y‖ := by
  rw [← densityMean_norm]
  change ‖densityMean N (-(inverse M N y))‖ ≤ _
  rw [map_neg, norm_neg]
  exact inverse_mean_bound h y

theorem eventually_response_bounds (hM : 0 < M) :
    ∃ U V : ℝ, 0 ≤ U ∧ 0 ≤ V ∧ ∀ᶠ N : ℕ in atTop, ∀ y : Traces N,
      ‖response M N y‖ ≤ U * ‖y‖ ∧
      Real.sqrt (∑ j, ‖(response M N y j).1‖ ^ 2) ≤ V / Real.sqrt (N : ℝ) * ‖y‖ := by
  refine ⟨totalBound M, meanResponseBound M, totalBound_nonneg hM,
    meanResponseBound_nonneg hM, ?_⟩
  filter_upwards [eventually_ready hM] with N h y
  exact ⟨response_bound h y, response_mean_bound h y⟩

end FPW.HankelArray
