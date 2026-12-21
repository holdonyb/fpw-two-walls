import FPW.HankelArrayBasic
import FPW.RingPhysical

/-!
# Physical mean interaction on the full array

The original angle indexing is Fin N. The circulant estimate uses ZMod N.
The index equivalence below preserves the actual centres and the square
mean, so no dimension factor is lost in the conversion.
-/

open Filter Complex
open scoped Real Topology

noncomputable section
namespace FPW.HankelArray
open CircleSelf

variable {N : ℕ}

def coeff (i j : Fin N) : ℂ :=
  if i = j then 0 else physicalH0 ‖ringCenter i - ringCenter j‖

def entry (i j : Fin N) : Density →L[ℂ] Trace :=
  (ContinuousLinearMap.inl ℂ ℂ logCircleTraces).comp
    (coeff i j • ContinuousLinearMap.fst ℂ ℂ logCircleSources)

def interaction (N : ℕ) : Densities N →L[ℂ] Traces N :=
  blocks entry

theorem entry_apply (i j : Fin N) (p : Density) : entry i j p = (coeff i j * p.1, 0) :=
  rfl

theorem interaction_apply (p : Densities N) (i : Fin N) :
    interaction N p i = (∑ j, coeff i j * (p j).1, 0) := by
  rw [interaction, blocks_apply]
  exact (map_sum (ContinuousLinearMap.inl ℂ ℂ logCircleTraces)
    (fun j ↦ coeff i j * (p j).1) Finset.univ).symm

theorem projection_interaction (N : ℕ) :
    (projection N).comp (interaction N) = interaction N := by
  apply ContinuousLinearMap.ext
  intro p
  apply PiLp.ext
  intro i
  rw [ContinuousLinearMap.comp_apply, projection_apply, interaction_apply]

section ChangeIndex
variable [NeZero N]

def idx (N : ℕ) [NeZero N] : Fin N ≃ ZMod N where
  toFun j := (j.val : ZMod N)
  invFun j := ⟨j.val, j.val_lt⟩
  left_inv j := Fin.ext (ZMod.val_natCast_of_lt j.isLt)
  right_inv j := ZMod.natCast_zmod_val j

theorem centre_idx (i : Fin N) : microRingCenter (idx N i) = ringCenter i := by
  have h := ZMod.stdAddChar_coe (N := N) (i.val : ℤ)
  push_cast at h
  change microRingCenter (i.val : ZMod N) = _
  rw [microRingCenter, h, ringCenter, ringRadius, ringAngle]
  push_cast
  congr 2
  ring

theorem coeff_idx (i j : Fin N) :
    microRingMatrix N physicalH0 (idx N i) (idx N j) = coeff i j := by
  simp only [microRingMatrix, Matrix.of_apply, (idx N).injective.eq_iff, centre_idx, coeff]

def means (p : Densities N) (j : ZMod N) : ℂ := (p ((idx N).symm j)).1

theorem means_idx (p : Densities N) (j : Fin N) : means p (idx N j) = (p j).1 := by
  rw [means, Equiv.symm_apply_apply]

theorem means_rms (p : Densities N) :
    ringL2 (means p) ≤ ‖p‖ / Real.sqrt (N : ℝ) := by
  rw [ringL2, rms, ← (idx N).sum_comp (fun j ↦ ‖means p j‖ ^ 2)]
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [means_idx]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le _) 2

theorem interaction_idx (p : Densities N) (i : Fin N) :
    interaction N p i = (Matrix.mulVec (microRingMatrix N physicalH0) (means p) (idx N i), 0) := by
  rw [interaction_apply, Matrix.mulVec, dotProduct,
    ← (idx N).sum_comp (fun j ↦ microRingMatrix N physicalH0 (idx N i) j * means p j)]
  simp only [coeff_idx, means_idx]

theorem interaction_rms (p : Densities N) :
    ‖interaction N p‖ / Real.sqrt (N : ℝ) =
      ringL2 (Matrix.mulVec (microRingMatrix N physicalH0) (means p)) := by
  rw [rms, ringL2, ← (idx N).sum_comp
    (fun j ↦ ‖Matrix.mulVec (microRingMatrix N physicalH0) (means p) j‖ ^ 2)]
  simp only [interaction_idx, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]

theorem interaction_norm (N : ℕ) [NeZero N] :
    ‖interaction N‖ ≤ physicalRingConstant * (N : ℝ) ^ ((1 : ℝ) / 3) := by
  have hc := physicalRingConstant_nonneg
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  apply (div_le_div_iff_of_pos_right (by positivity : 0 < Real.sqrt (N : ℝ))).mp
  rw [interaction_rms, mul_div_assoc]
  exact (physicalH0_ringVec (means x)).trans (mul_le_mul_of_nonneg_left (means_rms x)
    (by positivity))

end ChangeIndex

/-- The large interaction sees only the mean of each input density. -/
def densityMean (N : ℕ) : Densities N →L[ℂ] Densities N :=
  bundle (X := Densities N) (Z := Density) fun i ↦
    ((ContinuousLinearMap.fst ℂ ℂ logCircleSources).prod
      (0 : Density →L[ℂ] logCircleSources)).comp
      (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin N ↦ Density) i)

theorem densityMean_apply (x : Densities N) (i : Fin N) :
    densityMean N x i = ((x i).1, 0) := rfl

theorem densityMean_norm (x : Densities N) :
    ‖densityMean N x‖ = Real.sqrt (∑ i, ‖(x i).1‖ ^ 2) := by
  rw [PiLp.norm_eq_of_L2]
  simp only [densityMean_apply, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]

theorem interaction_mean (x : Densities N) :
    interaction N (densityMean N x) = interaction N x := by
  apply PiLp.ext
  intro i
  rw [interaction_apply, interaction_apply]
  rfl

theorem densityMean_diagonal {M : ℝ} (h : GoodArray M N) (y : Traces N) :
    densityMean N ((diagonal h).symm y) = (diagonal h).symm (projection N y) := by
  apply PiLp.ext
  intro i
  rw [densityMean_apply, diagonal_symm_apply, diagonal_symm_apply, projection_apply]
  apply Prod.ext
  · rfl
  · change 0 = ((scaledEquiv scale scale_ne (h i)).symm ((y i).1, 0)).2
    symm
    apply norm_le_zero_iff.mp
    apply (scaledEquiv_symm_rest scale scale_ne (h i) ((y i).1, 0)).trans
    rw [norm_zero, mul_zero]

end FPW.HankelArray
