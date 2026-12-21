import FPW.Prelude
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.LinearAlgebra.Matrix.Circulant

/-!
# Fourier bound for the finite ring of microdisks

The discrete transform uses counting measure and a negative sign in the exponent.
The physical vector norm is the square root of the *mean* squared modulus.
The radial response is a parameter, so the matrix result needs no analytic
assumption on the radial kernel, even at the excluded self-interaction.
-/

noncomputable section

namespace FPW

open Finset Matrix
open scoped ComplexConjugate Real

variable {N : ℕ} [NeZero N]

/-- Counting-measure Fourier coefficient at frequency m. -/
def ringDFT (x : ZMod N → ℂ) (m : ZMod N) : ℂ :=
  ∑ j, ZMod.stdAddChar (-(j * m)) * x j

/-- The negative sign in the phase uses integer representatives before multiplication. -/
theorem ringDFT_exp (x : ZMod N → ℂ) (m : ZMod N) :
    ringDFT x m = ∑ j : ZMod N,
      Complex.exp (-(2 * (π : ℂ) * Complex.I * (j.val : ℂ) * (m.val : ℂ)) / (N : ℂ)) * x j := by
  refine sum_congr rfl fun j _ => ?_
  have h : ZMod.stdAddChar (-(j * m)) =
      Complex.exp (-(2 * (π : ℂ) * Complex.I * (j.val : ℂ) * (m.val : ℂ)) / (N : ℂ)) := by
    have hcast := ZMod.stdAddChar_coe (N := N) (-((j.val : ℤ) * (m.val : ℤ)))
    push_cast at hcast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hcast
    rw [hcast]
    congr 1
    ring
  rw [h]

/-- Character orthogonality with the counting-measure factor N. -/
theorem ring_char_orthogonality (i j : ZMod N) :
    ∑ m : ZMod N, ZMod.stdAddChar (-(i * m)) * conj (ZMod.stdAddChar (-(j * m))) =
      if i = j then (N : ℂ) else 0 := by
  have hc (a : ZMod N) : conj (ZMod.stdAddChar (-a)) = ZMod.stdAddChar a := by
    rw [ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj,
      AddChar.map_neg_eq_inv, inv_inv, ZMod.stdAddChar_apply]
  have ht (m : ZMod N) : -(i * m) + j * m = (j - i) * m := by ring
  simp only [hc, ← AddChar.map_add_eq_mul, ht]
  by_cases h : i = j
  · simp [h, ZMod.card]
  · rw [if_neg h]
    exact AddChar.sum_eq_zero_of_ne_one
      (ZMod.isPrimitive_stdAddChar N (sub_ne_zero.mpr (Ne.symm h)))

/-- Unscaled Parseval identity, proved by expanding the double sum. -/
theorem ring_parseval (x : ZMod N → ℂ) :
    ∑ m, ‖ringDFT x m‖ ^ 2 = (N : ℝ) * ∑ j, ‖x j‖ ^ 2 := by
  have h (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, h]
  calc
    _ = ∑ i, ∑ j, (∑ m : ZMod N, ZMod.stdAddChar (-(i * m)) *
          conj (ZMod.stdAddChar (-(j * m)))) * (x i * conj (x j)) := by
      simp only [ringDFT, map_sum, map_mul, sum_mul]
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      refine sum_congr rfl fun m _ => ?_
      ring
    _ = _ := by simp [ring_char_orthogonality, ite_mul, mul_sum]

/-- Reindex the row by i - j. No diagonalization hypothesis is used. -/
theorem ringDFT_circulant_mulVec (k x : ZMod N → ℂ) (m : ZMod N) :
    ringDFT (Matrix.circulant k *ᵥ x) m = ringDFT k m * ringDFT x m := by
  simp only [ringDFT, Matrix.mulVec, dotProduct, Matrix.circulant_apply, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_mul]
  refine Fintype.sum_equiv (Equiv.subRight j) _ _ fun i => ?_
  rw [Equiv.subRight_apply]
  have he : -(i * m) = -((i - j) * m) + -(j * m) := by ring
  rw [he, AddChar.map_add_eq_mul]
  ring

/-- Physical ℓ² norm with uniform probability measure on the ring. -/
def ringL2 (x : ZMod N → ℂ) : ℝ :=
  Real.sqrt ((∑ j, ‖x j‖ ^ 2) / (N : ℝ))

theorem ringL2_nonneg (x : ZMod N → ℂ) : 0 ≤ ringL2 x :=
  Real.sqrt_nonneg _

theorem ringL2_sq (x : ZMod N → ℂ) :
    ringL2 x ^ 2 = (∑ j, ‖x j‖ ^ 2) / (N : ℝ) := by
  rw [ringL2, Real.sq_sqrt]
  positivity

/-- There are two powers of N since the Fourier coefficients are unnormalized. -/
theorem ring_normalized_parseval (x : ZMod N → ℂ) :
    ringL2 x ^ 2 = (∑ m, ‖ringDFT x m‖ ^ 2) / (N : ℝ) ^ 2 := by
  rw [ringL2_sq, ring_parseval]
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  field_simp

/-- A uniform estimate for the scalar sums gives the full normalized vector bound. -/
theorem ringL2_circulant_le (k x : ZMod N → ℂ) {B : ℝ}
    (hB : ∀ m, ‖ringDFT k m‖ ≤ B) :
    ringL2 (Matrix.circulant k *ᵥ x) ≤ B * ringL2 x := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  apply (sq_le_sq₀ (ringL2_nonneg _) (mul_nonneg hB0 (ringL2_nonneg x))).mp
  rw [mul_pow, ring_normalized_parseval, ring_normalized_parseval, ← mul_div_assoc, mul_sum]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  refine sum_le_sum fun m _ => ?_
  rw [ringDFT_circulant_mulVec, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right
    ((sq_le_sq₀ (norm_nonneg _) hB0).mpr (hB m)) (sq_nonneg _)

/-- Positive-phase unit mode, with eigenvalue given by the negative-phase sum. -/
def ringMode (m j : ZMod N) : ℂ := ZMod.stdAddChar (j * m)

theorem ringMode_eigen (k : ZMod N → ℂ) (m i : ZMod N) :
    (Matrix.circulant k *ᵥ ringMode m) i = ringDFT k m * ringMode m i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.circulant_apply, ringMode, ringDFT, sum_mul]
  refine Fintype.sum_equiv (Equiv.subLeft i) _ _ fun j => ?_
  rw [Equiv.subLeft_apply]
  have he : j * m = -((i - j) * m) + i * m := by ring
  rw [he, AddChar.map_add_eq_mul]
  ring

theorem ringL2_mul_mode (c : ℂ) (m : ZMod N) :
    ringL2 (fun j => c * ringMode m j) = ‖c‖ := by
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp only [ringL2, norm_mul, ringMode, ZMod.stdAddChar_apply, Circle.norm_coe,
    mul_one, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ hn, Real.sqrt_sq (norm_nonneg _)]

theorem ringL2_mode (m : ZMod N) : ringL2 (ringMode m) = 1 := by
  simpa only [one_mul, norm_one] using ringL2_mul_mode 1 m

/-- The maximum of the magnitudes of the counting-measure Fourier coefficients. -/
def ringFourierMax (k : ZMod N → ℂ) : ℝ :=
  univ.sup' univ_nonempty (fun m => ‖ringDFT k m‖)

theorem ringDFT_le_max (k : ZMod N → ℂ) (m : ZMod N) :
    ‖ringDFT k m‖ ≤ ringFourierMax k :=
  le_sup' (fun a => ‖ringDFT k a‖) (mem_univ m)

/-- Induced matrix norm using the normalized ℓ² unit ball on both sides. -/
def ringL2OpNorm (A : Matrix (ZMod N) (ZMod N) ℂ) : ℝ :=
  sSup {r | ∃ x : ZMod N → ℂ, ringL2 x ≤ 1 ∧ ringL2 (A *ᵥ x) = r}

/-- The bound is sharp. A maximizing character attains the operator norm. -/
theorem ringL2OpNorm_circulant (k : ZMod N → ℂ) :
    ringL2OpNorm (Matrix.circulant k) = ringFourierMax k := by
  have hx : IsGreatest {r | ∃ x : ZMod N → ℂ, ringL2 x ≤ 1 ∧
      ringL2 (Matrix.circulant k *ᵥ x) = r} (ringFourierMax k) := by
    constructor
    · obtain ⟨m, _, hm⟩ := exists_mem_eq_sup' univ_nonempty (fun a => ‖ringDFT k a‖)
      refine ⟨ringMode m, (ringL2_mode m).le, ?_⟩
      rw [show Matrix.circulant k *ᵥ ringMode m =
          (fun i => ringDFT k m * ringMode m i) from funext (ringMode_eigen k m)]
      exact (ringL2_mul_mode _ _).trans hm.symm
    · rintro _ ⟨x, hx, rfl⟩
      have hmax : 0 ≤ ringFourierMax k := (norm_nonneg _).trans (ringDFT_le_max k 0)
      exact (ringL2_circulant_le k x (ringDFT_le_max k)).trans
        (mul_le_of_le_one_right hmax hx)
  exact hx.csSup_eq

/-! ## Geometry and the actual off-diagonal interaction -/

/-- Centers on the circle of radius N/5, identified with complex numbers. -/
def microRingCenter (i : ZMod N) : ℂ :=
  (((N : ℝ) / 5 : ℝ) : ℂ) * ZMod.stdAddChar i

private theorem ring_character_chord (l : ZMod N) :
    ‖ZMod.stdAddChar l - 1‖ = 2 * Real.sin (π * (l.val : ℝ) / N) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hl : (l.val : ℝ) < N := by exact_mod_cast l.val_lt
  have hs : 0 ≤ Real.sin (π * (l.val : ℝ) / N) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      ((div_le_iff₀ hn).2 (mul_le_mul_of_nonneg_left hl.le Real.pi_pos.le))
  have harg : 2 * (π : ℂ) * Complex.I * (l.val : ℂ) / (N : ℂ) =
      Complex.I * ((2 * (π * (l.val : ℝ) / N) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, harg, Complex.norm_exp_I_mul_ofReal_sub_one,
    mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0), Real.norm_of_nonneg (by positivity)]

/-- The representative of i - j lies in [0,N), so no absolute value is missing. -/
theorem microRingCenter_chord (i j : ZMod N) :
    ‖microRingCenter i - microRingCenter j‖ =
      2 * ((N : ℝ) / 5) * Real.sin (π * ((i - j).val : ℝ) / N) := by
  have hsub : ZMod.stdAddChar i - ZMod.stdAddChar j =
      (ZMod.stdAddChar (i - j) - 1) * ZMod.stdAddChar j := by
    rw [sub_mul, one_mul, ← AddChar.map_add_eq_mul, sub_add_cancel]
  rw [microRingCenter, microRingCenter, ← mul_sub, hsub, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity), ring_character_chord,
    ZMod.stdAddChar_apply, Circle.norm_coe]
  ring

/-- The difference kernel has zero diagonal. H is the radial response at positive distance. -/
def microRingKernel (H : ℝ → ℂ) (l : ZMod N) : ℂ :=
  if l = 0 then 0 else H (2 * ((N : ℝ) / 5) * Real.sin (π * (l.val : ℝ) / N))

/-- Physical interaction matrix defined from pairwise distances, omitting self-interaction. -/
def microRingMatrix (N : ℕ) [NeZero N] (H : ℝ → ℂ) : Matrix (ZMod N) (ZMod N) ℂ :=
  Matrix.of fun i j => if i = j then 0 else H ‖microRingCenter i - microRingCenter j‖

theorem microRingMatrix_eq_circulant (H : ℝ → ℂ) :
    microRingMatrix N H = Matrix.circulant (microRingKernel H) := by
  ext i j
  simp only [microRingMatrix, Matrix.of_apply, Matrix.circulant_apply, microRingKernel,
    sub_eq_zero, microRingCenter_chord]

/-- Explicit scalar sum over the N-1 nonzero differences. -/
def microRingFourierSum (H : ℝ → ℂ) (m : ZMod N) : ℂ :=
  ∑ l ∈ (univ : Finset (ZMod N)).erase 0,
    Complex.exp (-(2 * (π : ℂ) * Complex.I * (l.val : ℂ) * (m.val : ℂ)) / (N : ℂ)) *
    H (2 * ((N : ℝ) / 5) * Real.sin (π * (l.val : ℝ) / N))

theorem microRingKernel_dft (H : ℝ → ℂ) (m : ZMod N) :
    ringDFT (microRingKernel H) m = microRingFourierSum H m := by
  have hz : microRingKernel H (0 : ZMod N) = 0 := by simp [microRingKernel]
  rw [ringDFT_exp, ← sum_erase_add _ _ (mem_univ (0 : ZMod N)), hz, mul_zero, add_zero,
    microRingFourierSum]
  refine sum_congr rfl fun l hl => ?_
  rw [microRingKernel, if_neg (mem_erase.mp hl).1]

/-- A uniform bound for the explicit sums suffices for every input on the ring. -/
theorem microRing_mulVec_le (H : ℝ → ℂ) (x : ZMod N → ℂ) {B : ℝ}
    (hB : ∀ m : ZMod N, ‖microRingFourierSum H m‖ ≤ B) :
    ringL2 (microRingMatrix N H *ᵥ x) ≤ B * ringL2 x := by
  rw [microRingMatrix_eq_circulant]
  apply ringL2_circulant_le
  intro m
  rw [microRingKernel_dft]
  exact hB m

/-- Exact operator norm of the physical ring in normalized ℓ². -/
theorem microRing_opNorm_eq_max (H : ℝ → ℂ) :
    ringL2OpNorm (microRingMatrix N H) =
      univ.sup' univ_nonempty (fun m : ZMod N => ‖microRingFourierSum H m‖) := by
  rw [microRingMatrix_eq_circulant, ringL2OpNorm_circulant]
  simp only [ringFourierMax, microRingKernel_dft]

/-- Transfer a pointwise estimate for the scalar sums to the induced operator norm. -/
theorem microRing_opNorm_le (H : ℝ → ℂ) {B : ℝ}
    (hB : ∀ m : ZMod N, ‖microRingFourierSum H m‖ ≤ B) :
    ringL2OpNorm (microRingMatrix N H) ≤ B := by
  rw [microRing_opNorm_eq_max]
  apply Finset.sup'_le
  exact fun m _ => hB m

end FPW
