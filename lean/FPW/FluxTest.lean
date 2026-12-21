import FPW.FluxCut
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Complex test functions localized away from a zero boundary

The cutoff suppresses an open neighborhood of every zero. All identities use
real Fréchet derivatives in the two Cartesian directions.
-/

noncomputable section
namespace FPW.Flow
open Set Filter
open scoped Topology ComplexConjugate

def cost (u : Field) (x : ℂ) : ℝ :=
  ‖fderiv ℝ u x 1‖^2 + ‖fderiv ℝ u x Complex.I‖^2

def pair (u : Field) (φ : ℂ → ℝ) (x : ℂ) : ℂ :=
  star (u x) * ((fderiv ℝ φ x 1 : ℂ) * fderiv ℝ u x 1 +
    (fderiv ℝ φ x Complex.I : ℂ) * fderiv ℝ u x Complex.I)

theorem cost_nonneg (u : Field) (x : ℂ) : 0 ≤ cost u x :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

def test (u : Field) (φ : ℂ → ℝ) (n : ℕ) (x : ℂ) : ℂ :=
  (φ x : ℂ) * (cut n (‖u x‖^2) : ℂ) * star (u x)

def extra (u : Field) (φ : ℂ → ℝ) (n : ℕ) (x : ℂ) : ℂ :=
  (fderiv ℝ (test u φ n) x 1 * fderiv ℝ u x 1 +
    fderiv ℝ (test u φ n) x Complex.I * fderiv ℝ u x Complex.I) -
    (φ x : ℂ) * (cut n (‖u x‖^2) : ℂ) * (cost u x : ℂ) -
    (cut n (‖u x‖^2) : ℂ) * pair u φ x

theorem test_dot (u : Field) (φ : ℂ → ℝ) (n : ℕ) (x : ℂ) :
    fderiv ℝ (test u φ n) x 1 * fderiv ℝ u x 1 +
      fderiv ℝ (test u φ n) x Complex.I * fderiv ℝ u x Complex.I =
    (φ x : ℂ) * (cut n (‖u x‖^2) : ℂ) * (cost u x : ℂ) +
      (cut n (‖u x‖^2) : ℂ) * pair u φ x + extra u φ n x := by
  unfold extra
  abel

variable {Ω : Set ℂ} {u : Field} {φ : ℂ → ℝ}

theorem test_zero_near (hu : Continuous u) {x : ℂ} (hx : u x = 0)
    (φ : ℂ → ℝ) (n : ℕ) : test u φ n =ᶠ[𝓝 x] 0 := by
  have h : Continuous (fun y => ‖u y‖^2) := hu.norm.pow 2
  have hs : ‖u x‖^2 < 1 / ((n : ℝ) + 1) := by rw [hx, norm_zero, zero_pow (by decide)]; positivity
  filter_upwards [h.continuousAt.eventually (gt_mem_nhds hs)] with y hy
  simp only [test, cut_zero n (le_of_lt hy), Complex.ofReal_zero, mul_zero, zero_mul, Pi.zero_apply]

theorem test_tsupport (hu : Continuous u) (hz : ∀ x ∉ Ω, u x = 0)
    (φ : ℂ → ℝ) (n : ℕ) : tsupport (test u φ n) ⊆ Ω := by
  intro x hx
  by_contra h
  exact (notMem_tsupport_iff_eventuallyEq.mpr (test_zero_near hu (hz x h) φ n)) hx

theorem test_compact (u : Field) (hc : HasCompactSupport φ) (n : ℕ) :
    HasCompactSupport (test u φ n) := by
  have hv := hc.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  exact (hv.mul_right (f' := fun x => (cut n (‖u x‖^2) : ℂ))).mul_right
    (f' := fun x => star (u x))

theorem test_C1 (hΩ : IsOpen Ω) (hu : Continuous u) (hz : ∀ x ∉ Ω, u x = 0)
    (hd : ContDiffOn ℝ 2 u Ω) (hφ : ContDiff ℝ 1 φ) (n : ℕ) :
    ContDiff ℝ 1 (test u φ n) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ Ω
  · have h : ContDiffAt ℝ 1 u x := (hd.contDiffAt (hΩ.mem_nhds hx)).of_le (by norm_num)
    have hp := Complex.ofRealCLM.contDiff.contDiffAt.comp x hφ.contDiffAt
    have hc := Complex.ofRealCLM.contDiff.contDiffAt.comp x
      ((cut_C1 n).contDiffAt.comp x (h.norm_sq ℝ))
    exact (hp.mul hc).mul (Complex.conjCLE.contDiff.contDiffAt.comp x h)
  · exact (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq (test_zero_near hu (hz x hx) φ n)

private theorem inner_eq (z w : ℂ) : inner ℝ z w = (star z * w).re := by
  rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply']
  rfl

private theorem dtest {x : ℂ} (hd : DifferentiableAt ℝ u x) (hφ : DifferentiableAt ℝ φ x)
    (n : ℕ) (e : ℂ) :
    fderiv ℝ (test u φ n) x e =
      (φ x : ℂ) * (cut n (‖u x‖^2) : ℂ) * star (fderiv ℝ u x e) +
      star (u x) * ((φ x : ℂ) *
        ((cutD n (‖u x‖^2) * (2 * (star (u x) * fderiv ℝ u x e).re) : ℝ) : ℂ) +
        (cut n (‖u x‖^2) : ℂ) * (fderiv ℝ φ x e : ℂ)) := by
  have hp := Complex.ofRealCLM.hasFDerivAt.comp x hφ.hasFDerivAt
  have hc := Complex.ofRealCLM.hasFDerivAt.comp x
    ((cut_hasDerivAt n _).comp_hasFDerivAt x hd.hasFDerivAt.norm_sq)
  have hv := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x hd.hasFDerivAt
  have ht := DFunLike.congr_fun (((hp.mul hc).mul hv).fderiv) e
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul, two_smul, ← two_mul] at ht
  have he : (innerSL ℝ (u x)) (fderiv ℝ u x e) = (star (u x) * fderiv ℝ u x e).re :=
    inner_eq _ _
  rw [he] at ht
  exact ht

private def direction (t : ℝ) (z w : ℂ) : ℂ :=
  (t : ℂ) * ((star z * w).re : ℂ) * (star z * w)

private theorem direction_re {t : ℝ} (ht : 0 ≤ t) (z w : ℂ) : 0 ≤ (direction t z w).re := by
  have he : (direction t z w).re = t * (star z * w).re^2 := by
    simp only [direction, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [he]
  exact mul_nonneg ht (sq_nonneg _)

private theorem direction_bound {t : ℝ} (ht : 0 ≤ t) (z w : ℂ) :
    ‖direction t z w‖ ≤ t * ‖z‖^2 * ‖w‖^2 := by
  rw [direction, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg ht, Real.norm_eq_abs]
  calc
    _ ≤ t * ‖star z * w‖ * ‖star z * w‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Complex.abs_re_le_norm _) ht) (norm_nonneg _)
    _ = t * ‖z‖^2 * ‖w‖^2 := by rw [norm_mul, norm_star]; ring

private theorem extra_eq (hΩ : IsOpen Ω) (hu : Continuous u) (hz : ∀ x ∉ Ω, u x = 0)
    (hd : ContDiffOn ℝ 2 u Ω) (hφ : ContDiff ℝ 1 φ) (n : ℕ) (x : ℂ) :
    extra u φ n x =
      direction (2 * φ x * cutD n (‖u x‖^2)) (u x) (fderiv ℝ u x 1) +
      direction (2 * φ x * cutD n (‖u x‖^2)) (u x) (fderiv ℝ u x Complex.I) := by
  by_cases hx : x ∈ Ω
  · have hdu := (hd.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)
    have hp := hφ.differentiable (by norm_num) x
    rw [extra, dtest hdu hp, dtest hdu hp, cost, pair, direction, direction]
    simp only [Complex.ofReal_add, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
      Complex.star_def, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  · have hux := hz x hx
    have ht : fderiv ℝ (test u φ n) x = 0 := by
      rw [(test_zero_near hu hux φ n).fderiv_eq]
      exact (hasFDerivAt_const (0 : ℂ) x).fderiv
    have hc := cut_zero n (s := ‖u x‖^2) (by rw [hux, norm_zero, zero_pow (by decide)]; positivity)
    rw [extra, ht, hc, hux]
    simp [direction]

theorem extra_re_nonneg (hΩ : IsOpen Ω) (hu : Continuous u) (hz : ∀ x ∉ Ω, u x = 0)
    (hd : ContDiffOn ℝ 2 u Ω) (hφ : ContDiff ℝ 1 φ) (n : ℕ) (x : ℂ) (hx : 0 ≤ φ x) :
    0 ≤ (extra u φ n x).re := by
  rw [extra_eq hΩ hu hz hd hφ, Complex.add_re]
  have hp := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hx)
    (cutD_nonneg n (‖u x‖^2))
  exact add_nonneg (direction_re hp _ _) (direction_re hp _ _)

theorem extra_bound (hΩ : IsOpen Ω) (hu : Continuous u) (hz : ∀ x ∉ Ω, u x = 0)
    (hd : ContDiffOn ℝ 2 u Ω) (hφ : ContDiff ℝ 1 φ) (n : ℕ) (x : ℂ) (hx : 0 ≤ φ x) :
    ‖extra u φ n x‖ ≤ 8 * φ x * cost u x := by
  rw [extra_eq hΩ hu hz hd hφ]
  have hp := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hx)
    (cutD_nonneg n (‖u x‖^2))
  refine (norm_add_le _ _).trans ((add_le_add (direction_bound hp _ _) (direction_bound hp _ _)).trans ?_)
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_right _ (cost_nonneg u x)
  calc
    _ = 2 * φ x * (‖u x‖^2 * cutD n (‖u x‖^2)) := by ring
    _ ≤ 2 * φ x * 4 := mul_le_mul_of_nonneg_left (cutD_bound n (sq_nonneg _))
      (mul_nonneg (by norm_num) hx)
    _ = 8 * φ x := by ring

theorem extra_zero (hΩ : IsOpen Ω) (hu : Continuous u) (hz : ∀ x ∉ Ω, u x = 0)
    (hd : ContDiffOn ℝ 2 u Ω) (hφ : ContDiff ℝ 1 φ) (n : ℕ) (x : ℂ)
    (hx : ‖u x‖^2 * cutD n (‖u x‖^2) = 0) : extra u φ n x = 0 := by
  rw [extra_eq hΩ hu hz hd hφ]
  rcases mul_eq_zero.mp hx with h | h
  · have hux := norm_eq_zero.mp (sq_eq_zero_iff.mp h)
    simp [direction, hux]
  · simp [direction, h]

end FPW.Flow
