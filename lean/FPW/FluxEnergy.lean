import FPW.FluxCut
import FPW.FluxTest
import FPW.FluxWeak

/-!
# Localized energy and imaginary current for a continuous zero extension

All weak tests have compact support inside the given open set. The cost is
integrated with a cutoff, without assuming the zero extension belongs to
a global Sobolev space or that the boundary is regular.
-/

noncomputable section
namespace FPW.Flow
open Filter Set MeasureTheory
open scoped Topology ComplexConjugate

variable {k : ℝ} {Ω : Set ℂ} {u : Field} {φ : ℂ → ℝ}

private theorem pair_continuous (hΩ : IsOpen Ω) (hu : Continuous u) (hd : Helmholtz k u Ω)
    (hφ : ContDiff ℝ 1 φ) (hs : tsupport (fderiv ℝ φ) ⊆ Ω) :
    Continuous (pair u φ) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ tsupport (fderiv ℝ φ)
  · have h (e : ℂ) : ContinuousAt
        (fun y => (fderiv ℝ φ y e : ℂ) * fderiv ℝ u y e) x :=
      (Complex.continuous_ofReal.comp
        ((hφ.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := e)))).continuousAt.mul
          ((directional_C1 hΩ hd e).continuousOn.continuousAt (hΩ.mem_nhds (hs hx)))
    exact hu.continuousAt.star.mul ((h 1).add (h Complex.I))
  · refine (continuousAt_const (y := (0:ℂ))).congr ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp [pair, hy]

private theorem pair_compact (u : Field) (hc : HasCompactSupport φ) :
    HasCompactSupport (pair u φ) := by
  refine HasCompactSupport.of_support_subset_isCompact (hc.fderiv ℝ) ?_
  intro x hx
  by_contra h
  exact hx (by simp [pair, (notMem_tsupport_iff_eventuallyEq.mp h).eq_of_nhds])

theorem pair_integrable (hΩ : IsOpen Ω) (hu : Continuous u) (hd : Helmholtz k u Ω)
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hs : tsupport (fderiv ℝ φ) ⊆ Ω) :
    Integrable (pair u φ) :=
  (pair_continuous hΩ hu hd hφ hs).integrable_of_hasCompactSupport (pair_compact u hc)

private theorem cut_composed (hu : Continuous u) (n : ℕ) :
    Continuous (fun x => cut n (‖u x‖ ^ 2)) :=
  (cut_continuous n).comp (hu.norm.pow 2)

theorem cut_pair_integrable (hΩ : IsOpen Ω) (hu : Continuous u) (hd : Helmholtz k u Ω)
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hs : tsupport (fderiv ℝ φ) ⊆ Ω)
    (n : ℕ) : Integrable (fun x => (cut n (‖u x‖ ^ 2) : ℂ) * pair u φ x) :=
  ((Complex.continuous_ofReal.comp (cut_composed hu n)).mul
    (pair_continuous hΩ hu hd hφ hs)).integrable_of_hasCompactSupport
      ((pair_compact u hc).mul_left (f := fun x => (cut n (‖u x‖ ^ 2) : ℂ)))

/-- At every point outside the open set the cutoff vanishes in a full
neighborhood, so no bound on the gradient there is needed. -/
theorem energy_cut_integrable (hΩ : IsOpen Ω) (hu : Continuous u)
    (hz : ∀ x ∉ Ω, u x = 0) (hd : Helmholtz k u Ω)
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (n : ℕ) :
    Integrable (fun x => φ x * cut n (‖u x‖ ^ 2) * cost u x) := by
  have h : Continuous (fun x => φ x * cut n (‖u x‖ ^ 2) * cost u x) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ Ω
    · have hdir (e : ℂ) : ContinuousAt (fun y => ‖fderiv ℝ u y e‖ ^ 2) x :=
        ((directional_C1 hΩ hd e).continuousOn.continuousAt (hΩ.mem_nhds hx)).norm.pow 2
      exact (hφ.continuous.mul (cut_composed hu n)).continuousAt.mul
        ((hdir 1).add (hdir Complex.I))
    · have hx' : ‖u x‖ ^ 2 < 1 / ((n : ℝ) + 1) := by
        rw [hz x hx, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
        positivity
      refine (continuousAt_const (y := (0:ℝ))).congr ?_
      filter_upwards [(hu.norm.pow 2).continuousAt.eventually (gt_mem_nhds hx')] with y hy
      simp [cut_zero n hy.le]
  exact h.integrable_of_hasCompactSupport
    ((hc.mul_right (f' := fun x => cut n (‖u x‖ ^ 2))).mul_right (f' := cost u))

private theorem mass_integrable (k : ℝ) (hu : Continuous u)
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    Integrable (fun x => k ^ 2 * φ x * ‖u x‖ ^ 2) :=
  ((continuous_const.mul hφ.continuous).mul (hu.norm.pow 2)).integrable_of_hasCompactSupport
    ((hc.mul_left (f := fun _ => k ^ 2)).mul_right (f' := fun x => ‖u x‖ ^ 2))

private def weakProduct (u : Field) (φ : ℂ → ℝ) (n : ℕ) (x : ℂ) : ℂ :=
  fderiv ℝ (test u φ n) x 1 * fderiv ℝ u x 1 +
    fderiv ℝ (test u φ n) x Complex.I * fderiv ℝ u x Complex.I

private theorem weakProduct_re (u : Field) (φ : ℂ → ℝ) (n : ℕ) (x : ℂ) :
    (weakProduct u φ n x).re =
      φ x * cut n (‖u x‖ ^ 2) * cost u x +
        cut n (‖u x‖ ^ 2) * (pair u φ x).re + (extra u φ n x).re := by
  rw [weakProduct, test_dot]
  simp [Complex.mul_re, Complex.mul_im]

private theorem weakProduct_im (u : Field) (φ : ℂ → ℝ) (n : ℕ) (x : ℂ) :
    (weakProduct u φ n x).im =
      cut n (‖u x‖ ^ 2) * (pair u φ x).im + (extra u φ n x).im := by
  rw [weakProduct, test_dot]
  simp [Complex.mul_re, Complex.mul_im]

variable (hΩ : IsOpen Ω) (hu : Continuous u) (hz : ∀ x ∉ Ω, u x = 0)
  (hd : Helmholtz k u Ω) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
  (hs : tsupport (fderiv ℝ φ) ⊆ Ω) (hp : ∀ x, 0 ≤ φ x)

include hΩ hu hz hd hφ hc

private theorem product_integrable (n : ℕ) : Integrable (weakProduct u φ n) :=
  weak_lhs_integrable hΩ hd (test_C1 hΩ hu hz hd.1 hφ n)
    (test_compact u hc n) (test_tsupport hu hz φ n)

private theorem product_integral (n : ℕ) :
    (∫ x : ℂ, weakProduct u φ n x) =
      Complex.ofReal (∫ x : ℂ, k ^ 2 * φ x * ‖u x‖ ^ 2 * cut n (‖u x‖ ^ 2)) := by
  unfold weakProduct
  rw [weak hΩ hd (test_C1 hΩ hu hz hd.1 hφ n) (test_compact u hc n)
    (test_tsupport hu hz φ n), ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with x
  simp only [test, Complex.star_def, Complex.ofReal_mul, Complex.ofReal_pow]
  have h : (‖u x‖ : ℂ) ^ 2 = u x * conj (u x) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [h]
  ring

include hs in
theorem extra_integrable (n : ℕ) : Integrable (extra u φ n) := by
  have h : Integrable (fun x =>
      (φ x : ℂ) * (cut n (‖u x‖ ^ 2) : ℂ) * (cost u x : ℂ)) := by
    simp only [← Complex.ofReal_mul]
    exact (energy_cut_integrable hΩ hu hz hd hφ hc n).ofReal
  exact ((product_integrable hΩ hu hz hd hφ hc n).sub h).sub
    (cut_pair_integrable hΩ hu hd hφ hc hs n)

/-- The imaginary identity needs no sign condition on φ and no control on
where the derivative of φ is supported. -/
theorem flux_imag_identity (n : ℕ) :
    Integrable (fun x => cut n (‖u x‖ ^ 2) * (pair u φ x).im + (extra u φ n x).im) ∧
    (∫ x : ℂ, cut n (‖u x‖ ^ 2) * (pair u φ x).im + (extra u φ n x).im) = 0 := by
  simp only [← weakProduct_im]
  have hi := product_integrable hΩ hu hz hd hφ hc n
  refine ⟨hi.im, ?_⟩
  calc
    _ = (∫ x : ℂ, weakProduct u φ n x).im := integral_im hi
    _ = 0 := by rw [product_integral hΩ hu hz hd hφ hc, Complex.ofReal_im]

theorem flux_imag_integrable (_hs : tsupport (fderiv ℝ φ) ⊆ Ω)
    (_hp : ∀ x, 0 ≤ φ x) (n : ℕ) :
    Integrable (fun x => cut n (‖u x‖ ^ 2) * (pair u φ x).im + (extra u φ n x).im) :=
  (flux_imag_identity hΩ hu hz hd hφ hc n).1

theorem flux_imag_cut (_hs : tsupport (fderiv ℝ φ) ⊆ Ω)
    (_hp : ∀ x, 0 ≤ φ x) (n : ℕ) :
    (∫ x : ℂ, cut n (‖u x‖ ^ 2) * (pair u φ x).im + (extra u φ n x).im) = 0 :=
  (flux_imag_identity hΩ hu hz hd hφ hc n).2

include hs hp

/-- A uniform upper bound whose right side is independent of the cutoff
index. Both terms on the right are integrals of integrable functions. -/
theorem energy_cut_le (n : ℕ) :
    (∫ x : ℂ, φ x * cut n (‖u x‖ ^ 2) * cost u x) ≤
      (∫ x : ℂ, k ^ 2 * φ x * ‖u x‖ ^ 2) + ∫ x : ℂ, ‖pair u φ x‖ := by
  have hW := product_integrable hΩ hu hz hd hφ hc n
  have hR : Integrable (fun x => (weakProduct u φ n x).re) := hW.re
  have hP := (pair_integrable hΩ hu hd hφ hc hs).norm
  have hM := mass_integrable k hu hφ hc
  have hMc : Integrable (fun x => k ^ 2 * φ x * ‖u x‖ ^ 2 * cut n (‖u x‖ ^ 2)) := by
    refine hM.mul_bdd (c := 1) (cut_composed hu n).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (cut_nonneg _ _)]
    exact cut_le_one _ _
  calc
    _ ≤ ∫ x : ℂ, (weakProduct u φ n x).re + ‖pair u φ x‖ := by
      apply integral_mono (energy_cut_integrable hΩ hu hz hd hφ hc n) (hR.add hP)
      intro x
      dsimp only [Pi.add_apply]
      rw [weakProduct_re]
      have hmin := mul_le_mul_of_nonneg_left
        (abs_le.mp (Complex.abs_re_le_norm (pair u φ x))).1 (cut_nonneg n (‖u x‖ ^ 2))
      have hmax := mul_le_of_le_one_left (norm_nonneg (pair u φ x)) (cut_le_one n (‖u x‖ ^ 2))
      linarith only [hmin, hmax, extra_re_nonneg hΩ hu hz hd.1 hφ n x (hp x)]
    _ = (∫ x : ℂ, weakProduct u φ n x).re + ∫ x : ℂ, ‖pair u φ x‖ := by
      rw [integral_add hR hP]
      exact congrArg (· + ∫ x : ℂ, ‖pair u φ x‖) (integral_re hW)
    _ ≤ _ := by
      rw [product_integral hΩ hu hz hd hφ hc, Complex.ofReal_re]
      refine add_le_add (integral_mono hMc hM ?_) le_rfl
      intro x
      exact mul_le_of_le_one_right
        (mul_nonneg (mul_nonneg (sq_nonneg k) (hp x)) (sq_nonneg _)) (cut_le_one _ _)

theorem energy_bound :
    ∃ C : ℝ, ∀ n : ℕ, Integrable (fun x => φ x * cut n (‖u x‖ ^ 2) * cost u x) ∧
      (∫ x : ℂ, φ x * cut n (‖u x‖ ^ 2) * cost u x) ≤ C :=
  ⟨(∫ x : ℂ, k ^ 2 * φ x * ‖u x‖ ^ 2) + ∫ x : ℂ, ‖pair u φ x‖, fun n =>
    ⟨energy_cut_integrable hΩ hu hz hd hφ hc n, energy_cut_le hΩ hu hz hd hφ hc hs hp n⟩⟩

end FPW.Flow

