import FPW.HankelArrayInverse
import FPW.FocusScattering
import FPW.BoundarySampling

/-!
# Plane-wave response in the physical square mean

The mean-only centre approximation, sampling error, and the error of
inverting the leading scalar multiplier are estimated independently.
-/

open Filter Complex
open scoped Real Topology

noncomputable section
namespace FPW.HankelArray
open CircleSelf

variable {M : ℝ} {N : ℕ}

def deltaBound (M : ℝ) :=
  meanBound M * physicalRingConstant + (meanBound M + restBound) * CrossDisk.C

def planeErrorBound (M : ℝ) :=
  totalBound M + 2 * deltaBound M * meanBound M + reciprocalScale M physicalScale

theorem deltaBound_nonneg (hM : 0 < M) : 0 ≤ deltaBound M :=
  add_nonneg (mul_nonneg (meanBound_nonneg hM) physicalRingConstant_nonneg)
    (mul_nonneg (add_nonneg (meanBound_nonneg hM) restBound_nonneg) CrossDisk.C_pos.le)

theorem reciprocal_nonneg (M : ℝ) : 0 ≤ reciprocalScale M physicalScale := by
  have hb := CircleSelf.meanBound_pos
  unfold reciprocalScale
  positivity

theorem planeErrorBound_nonneg (hM : 0 < M) : 0 ≤ planeErrorBound M :=
  add_nonneg (add_nonneg (totalBound_nonneg hM)
    (mul_nonneg (mul_nonneg zero_le_two (deltaBound_nonneg hM)) (meanBound_nonneg hM)))
    (reciprocal_nonneg M)

theorem eventually_envelope (hM : 0 < M) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) * microEnvelope M N ≤ (N : ℝ)⁻¹ := by
  have hs : Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 (decay M) (decay_pos hM)).comp hs
  filter_upwards [ht.eventually_lt_const zero_lt_one, eventually_gt_atTop (0 : ℕ)] with N htN hN
  change Real.sqrt (N : ℝ) ^ (4 : ℝ) * Real.exp (-decay M * Real.sqrt (N : ℝ)) < 1 at htN
  have he : Real.sqrt (N : ℝ) ^ (4 : ℝ) = (N : ℝ) ^ 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.rpow_mul (by positivity),
      Real.rpow_two, Real.rpow_two, Real.sq_sqrt (by positivity)]
  rw [he] at htN
  rw [microEnvelope_eq, ← neg_mul, ← one_div]
  apply (le_div_iff₀ (by positivity : 0 < (N : ℝ))).mpr
  unfold decay at htN
  exact le_trans (le_of_eq (by ring)) htN.le

private theorem inv_le {p : ℝ} (hN : 0 < N) (hp : -1 ≤ p) :
    (N : ℝ)⁻¹ ≤ (N : ℝ) ^ p := by
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hN) hp

theorem delta_le (hM : 0 < M) (hN : 0 < N)
    (hμ : (N : ℝ) * microEnvelope M N ≤ (N : ℝ)⁻¹) :
    delta M N ≤ deltaBound M * (N : ℝ) ^ (-(1 / 6 : ℝ)) := by
  have hu := hμ.trans (inv_le hN (show (-1 : ℝ) ≤ -(1 / 6) by norm_num))
  rw [microEnvelope_eq, ← neg_mul] at hu
  unfold delta layerDelta deltaBound
  rw [add_mul (meanBound M * physicalRingConstant), mul_assoc (meanBound M + restBound)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hu CrossDisk.C_pos.le)
    (add_nonneg (meanBound_nonneg hM) restBound_nonneg))

def leading (M : ℝ) (N : ℕ) : Densities N :=
  WithLp.toLp 2 (fun i ↦ focusCircleLead M i)

theorem leading_diagonal (h : Ready M N) (j : Fin N) :
    ‖-((diagonal h.good).symm (sampleCenter N (planeWave 1 1)) j) -
      focusCircleLead M j‖ ≤ reciprocalScale M physicalScale / (N : ℝ) := by
  let y := sampleCenter N (planeWave 1 1)
  have hy : projection N y = y := by apply PiLp.ext; intro i; rfl
  have hp := densityMean_diagonal h.good y
  rw [hy] at hp
  have hpj : densityMean N ((diagonal h.good).symm y) j = (diagonal h.good).symm y j :=
    congrArg (fun x : Densities N ↦ x j) hp
  change ‖-((diagonal h.good).symm y j) - focusCircleLead M j‖ ≤ _
  rw [← hpj, densityMean_apply, diagonal_symm_apply, scaledEquiv_symm_mean]
  let p := planeWave 1 1 (ringCenter j)
  let u := (physicalScale * mean (microRadius M j))⁻¹
  let v := Complex.I * ((M * Real.sqrt (ringRadius N) * ringWeight j / (N : ℝ) : ℝ) : ℂ)
  have hv : focusLeadingDensity M j = -(v * p) := by
    unfold focusLeadingDensity v p
    push_cast
    ring
  change ‖-((u * p, 0) : Density) - ((focusLeadingDensity M j, 0) : Density)‖ ≤ _
  rw [hv, Prod.norm_def]
  simp only [Prod.fst_sub, Prod.fst_neg, Prod.snd_sub, Prod.snd_neg, neg_zero, sub_zero,
    norm_zero, max_eq_left (norm_nonneg _)]
  rw [show -(u * p) - -(v * p) = -((u - v) * p) by ring, norm_neg, norm_mul,
    show ‖p‖ = 1 from norm_planeWave _ _ _, mul_one]
  exact physical_reciprocal_micro h.pos j (h.good j)

private theorem approximate_abstract {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {A : X ≃L[ℂ] Y} {P : Y →L[ℂ] Y} {J R E : X →L[ℂ] Y} {B : Y →L[ℂ] X}
    {a b d u c δ : ℝ} (ha : 0 ≤ a) (hn : 0 < N)
    (hb : LayerBounds A P J R a b d u c N)
    (hB : LayerInverse A E δ B) (hE : E = J + R) (hD : δ = layerDelta a b d u c N)
    (hd : δ < 1 / 2) (f g : Y) (hg : P g = g) :
    0 ≤ δ ∧ ‖B f - A.symm g‖ ≤ 2 * ((a + b) * ‖f - g‖) +
      2 * δ * (a / Real.sqrt (N : ℝ) * ‖g‖) := by
  subst E δ
  exact ⟨(norm_nonneg _).trans (layer_preconditioned_bound ha hn hb),
    (layer_density_bounds ha hn hb hB hd f g hg).2⟩

theorem plane_approximation (h : Ready M N) :
    ‖response M N (planeSampleBound h.pos N).tr - leading M N‖ / Real.sqrt (N : ℝ) ≤
      totalBound M * microEnvelope M N + 2 * delta M N * (meanBound M / Real.sqrt (N : ℝ)) +
        reciprocalScale M physicalScale / (N : ℝ) := by
  let y := (planeSampleBound h.pos N).tr
  let g := sampleCenter N (planeWave 1 1)
  let z := (diagonal h.good).symm g
  have hg : projection N g = g := by apply PiLp.ext; intro i; rfl
  have htr : ‖y - g‖ ≤ Real.sqrt (N : ℝ) * microEnvelope M N := by
    simpa only [mul_one] using (planeSampleBound h.pos N).tr_sub_center_norm
  have hctr : ‖g‖ ≤ Real.sqrt (N : ℝ) := by
    simpa only [mul_one] using (planeSampleBound h.pos N).center_norm
  have hb := array_bounds h.pos h.count h.good h.small
  have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr h.count)
  obtain ⟨hd, haux⟩ := approximate_abstract (X := Densities N) (Y := Traces N)
    (meanBound_nonneg h.pos) h.count hb h.certificate rfl rfl h.perturb y g hg
  have hbase : ‖inverse M N y - z‖ ≤ totalBound M * (Real.sqrt (N : ℝ) * microEnvelope M N) +
        2 * delta M N * (meanBound M / Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by
    apply haux.trans
    apply add_le_add
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left htr (totalBound_nonneg h.pos)
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hctr
        (div_nonneg (meanBound_nonneg h.pos) hs.le)) (mul_nonneg zero_le_two hd)
  have hscalar : ‖-z - leading M N‖ ≤
      Real.sqrt (N : ℝ) * (reciprocalScale M physicalScale / (N : ℝ)) :=
    norm_of_uniform _ (div_nonneg (reciprocal_nonneg _) (Nat.cast_nonneg _))
      (leading_diagonal h)
  apply (div_le_iff₀ hs).mpr
  change ‖-(inverse M N y) - leading M N‖ ≤ _
  rw [← dist_eq_norm]
  apply (dist_triangle _ (-z) _).trans
  rw [dist_neg_neg, dist_eq_norm, dist_eq_norm]
  apply (add_le_add hbase hscalar).trans
  exact le_of_eq (by ring)

theorem eventually_plane_error (hM : 0 < M) :
    ∀ᶠ N : ℕ in atTop,
      Real.sqrt ((∑ j : Fin N, ‖response M N (planeSampleBound hM N).tr j -
        focusCircleLead M j‖ ^ 2) / (N : ℝ)) ≤ planeErrorBound M * (N : ℝ) ^ (-(2 / 3 : ℝ)) := by
  filter_upwards [eventually_ready hM, eventually_envelope hM] with N h hμ
  let x := response M N (planeSampleBound hM N).tr - leading M N
  change Real.sqrt ((∑ j, ‖x j‖ ^ 2) / (N : ℝ)) ≤ _
  rw [← rms]
  apply (plane_approximation h).trans
  have hN : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr h.count
  have hpos : 0 < (N : ℝ) := zero_lt_one.trans_le hN
  have hi := inv_le h.count (show (-1 : ℝ) ≤ -(2 / 3) by norm_num)
  have hu : microEnvelope M N ≤ (N : ℝ) ^ (-(2 / 3 : ℝ)) :=
    (le_mul_of_one_le_left (Real.exp_pos _).le hN).trans (hμ.trans hi)
  have hpow : (N : ℝ) ^ (-(1 / 6 : ℝ)) / Real.sqrt (N : ℝ) = (N : ℝ) ^ (-(2 / 3 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hpos]
    congr 1
    ring
  unfold planeErrorBound
  rw [add_mul, add_mul]
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left hu (totalBound_nonneg hM)) ?_) ?_
  · apply (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (delta_le hM h.count hμ) zero_le_two)
      (div_nonneg (meanBound_nonneg hM) (Real.sqrt_nonneg _))).trans
    rw [← hpow]
    exact le_of_eq (by ring)
  · rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hi (reciprocal_nonneg _)

end FPW.HankelArray
