import Mathlib.Analysis.PSeries
import Mathlib.Analysis.InnerProductSpace.Calculus
import FPW.Prelude
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Dirichlet inverse on the real strip

PI525 §1.2. The parameter `m` is the absolute value of a nonzero Fourier
frequency. The estimates hold for every real `m > 0`, before projection
to the high modes. All exponentials retain the full distance to the ends.
-/

noncomputable section
open Set MeasureTheory

namespace FPW

/-- Distance to the nearer end on the closed strip. -/
def stripDepth (T x : ℝ) : ℝ := min x (T - x)

theorem stripDepth_le_sub (T x y : ℝ) :
    stripDepth T x - stripDepth T y ≤ |x - y| := by
  unfold stripDepth
  apply sub_le_iff_le_add.mpr
  rcases le_total y (T - y) with hy | hy
  · rw [min_eq_left hy]
    exact (min_le_left _ _).trans (sub_le_iff_le_add.mp (le_abs_self _))
  · rw [min_eq_right hy]
    exact (min_le_right _ _).trans (by linarith [neg_le_abs (x - y)])

theorem stripDepth_lipschitz (T x y : ℝ) :
    |stripDepth T x - stripDepth T y| ≤ |x - y| := by
  apply abs_sub_le_iff.mpr
  exact ⟨stripDepth_le_sub T x y, (stripDepth_le_sub T y x).trans_eq (abs_sub_comm y x)⟩

theorem stripDepth_nonneg {T x : ℝ} (hx : x ∈ Icc 0 T) :
    0 ≤ stripDepth T x := le_min hx.1 (sub_nonneg.mpr hx.2)

@[simp] theorem stripDepth_middle (L : ℝ) : stripDepth (2 * L) L = L := by
  unfold stripDepth
  rw [show 2 * L - L = L by ring, min_self]

def stripWeight (T m x : ℝ) : ℝ := Real.exp (m * stripDepth T x)

theorem stripWeight_pos (T m x : ℝ) : 0 < stripWeight T m x := Real.exp_pos _

theorem stripWeight_transfer {m : ℝ} (hm : 0 ≤ m) (T x y : ℝ) :
    stripWeight T m x * Real.exp (-(m * |x - y|)) ≤ stripWeight T m y := by
  unfold stripWeight
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left (stripDepth_le_sub T x y) hm]

private theorem sinh_pos_aux {u : ℝ} (hu : 0 < u) : 0 < Real.sinh u := by
  rw [Real.sinh_eq]
  exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))) (by norm_num)

private theorem sinh_nonneg_aux {u : ℝ} (hu : 0 ≤ u) : 0 ≤ Real.sinh u := by
  rw [Real.sinh_eq]
  exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (by norm_num)

/-- Uniform bound for the harmonic multiplier, including the outer end. -/
theorem strip_sinh_ratio_le {u v : ℝ} (hv : 0 < v) (huv : u ≤ v) :
    Real.sinh u / Real.sinh v ≤ Real.exp (u - v) := by
  apply (div_le_iff₀ (sinh_pos_aux hv)).mpr
  rw [Real.sinh_eq, Real.sinh_eq, ← mul_div_assoc, mul_sub,
    ← Real.exp_add, ← Real.exp_add, sub_add_cancel]
  have h := Real.exp_le_exp.mpr (show u - v + -v ≤ -u by linarith)
  linarith

/-- Extension of unit data at T with zero data at 0. -/
def stripLift (T m x : ℝ) : ℝ := Real.sinh (m * x) / Real.sinh (m * T)

theorem stripLift_nonneg {T m x : ℝ} (hT : 0 < T) (hm : 0 < m) (hx : 0 ≤ x) :
    0 ≤ stripLift T m x :=
  div_nonneg (sinh_nonneg_aux (mul_nonneg hm.le hx)) (sinh_pos_aux (mul_pos hm hT)).le

theorem stripLift_le {T m x : ℝ} (hT : 0 < T) (hm : 0 < m) (hx : x ≤ T) :
    stripLift T m x ≤ Real.exp (-(m * (T - x))) := by
  rw [show -(m * (T - x)) = m * x - m * T by ring]
  exact strip_sinh_ratio_le (mul_pos hm hT) (mul_le_mul_of_nonneg_left hx hm.le)

theorem stripLift_weighted_le {T m x : ℝ} (hT : 0 < T) (hm : 0 < m)
    (hx : x ∈ Icc 0 T) : stripWeight T m x * stripLift T m x ≤ 1 := by
  refine (mul_le_mul_of_nonneg_left (stripLift_le hT hm hx.2)
    (stripWeight_pos T m x).le).trans ?_
  unfold stripWeight
  rw [← Real.exp_add, Real.exp_le_one_iff]
  rw [← sub_eq_add_neg]
  exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left (min_le_right _ _) hm.le)

@[simp] theorem stripLift_left (T m : ℝ) : stripLift T m 0 = 0 := by
  simp [stripLift]

theorem stripLift_right {T m : ℝ} (hT : 0 < T) (hm : 0 < m) :
    stripLift T m T = 1 := div_self (sinh_pos_aux (mul_pos hm hT)).ne'

/-- Positive Green kernel of -d²/dx² + m² with zero Dirichlet data. -/
def stripKernel (T m x y : ℝ) : ℝ :=
  Real.sinh (m * min x y) / m * stripLift T m (T - max x y)

theorem stripKernel_nonneg {T m x y : ℝ} (hT : 0 < T) (hm : 0 < m)
    (hx : x ∈ Icc 0 T) (hy : y ∈ Icc 0 T) : 0 ≤ stripKernel T m x y :=
  mul_nonneg (div_nonneg (sinh_nonneg_aux (mul_nonneg hm.le (le_min hx.1 hy.1))) hm.le)
    (stripLift_nonneg hT hm (sub_nonneg.mpr (max_le hx.2 hy.2)))

theorem stripKernel_exp_le {T m x y : ℝ} (hT : 0 < T) (hm : 0 < m)
    (hx : x ∈ Icc 0 T) (hy : y ∈ Icc 0 T) :
    stripKernel T m x y ≤ Real.exp (-(m * |x - y|)) / (2 * m) := by
  have he : Real.sinh (m * min x y) ≤ Real.exp (m * min x y) / 2 := by
    rw [Real.sinh_eq]
    linarith [Real.exp_pos (-(m * min x y))]
  have hdist : min x y - max x y = -|x - y| := by
    rcases le_total x y with h | h
    · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h), neg_neg]
    · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  have hl : T - max x y ≤ T := sub_le_self _ (hx.1.trans (le_max_left _ _))
  refine (mul_le_mul (div_le_div_of_nonneg_right he hm.le) (stripLift_le hT hm hl)
    (stripLift_nonneg hT hm (sub_nonneg.mpr (max_le hx.2 hy.2))) (by positivity)).trans_eq ?_
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← Real.exp_add,
    show m * min x y + -(m * (T - (T - max x y))) = m * (min x y - max x y) by ring,
    hdist, mul_neg]
  ring

theorem stripKernel_weighted_le {T m x y : ℝ} (hT : 0 < T) (hm : 0 < m)
    (hx : x ∈ Icc 0 T) (hy : y ∈ Icc 0 T) :
    stripWeight T m x * stripKernel T m x y ≤ stripWeight T m y / (2 * m) := by
  refine (mul_le_mul_of_nonneg_left (stripKernel_exp_le hT hm hx hy)
    (stripWeight_pos T m x).le).trans ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (stripWeight_transfer hm.le T x y) (by positivity)

/-- Action of the Dirichlet kernel on a complex-valued mode. -/
def stripGreen (T m : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y in (0 : ℝ)..T, stripKernel T m x y • f y

theorem stripGreen_weighted_le {T m x B : ℝ} (hT : 0 < T) (hm : 0 < m)
    (hx : x ∈ Icc 0 T) {f : ℝ → ℂ}
    (hf : ∀ y ∈ Icc 0 T, stripWeight T m y * ‖f y‖ ≤ B) :
    stripWeight T m x * ‖stripGreen T m f x‖ ≤ T / (2 * m) * B := by
  have hw := stripWeight_pos T m x
  have hbound : ∀ y ∈ Set.uIoc 0 T, ‖stripKernel T m x y • f y‖ ≤
      (B / (2 * m)) / stripWeight T m x := by
    intro y hy
    rw [Set.uIoc_of_le hT.le] at hy
    have hy' : y ∈ Icc 0 T := ⟨hy.1.le, hy.2⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (stripKernel_nonneg hT hm hx hy'),
      le_div_iff₀ hw, mul_comm _ (stripWeight T m x), ← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (stripKernel_weighted_le hT hm hx hy')
      (norm_nonneg (f y))).trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hf y hy') (by positivity)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [sub_zero, abs_of_pos hT] at h
  refine (mul_le_mul_of_nonneg_left h hw.le).trans_eq ?_
  rw [← mul_assoc, mul_div_cancel₀ _ hw.ne']
  ring

theorem stripLift_data_weighted_le {T m x : ℝ} (hT : 0 < T) (hm : 0 < m)
    (hx : x ∈ Icc 0 T) (z : ℂ) :
    stripWeight T m x * ‖stripLift T m x • z‖ ≤ ‖z‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (stripLift_nonneg hT hm hx.1), ← mul_assoc]
  exact mul_le_of_le_one_left (norm_nonneg _) (stripLift_weighted_le hT hm hx)

theorem stripGreen_lift_weighted_le {T m x B : ℝ} (hT : 0 < T) (hm : 0 < m)
    (hx : x ∈ Icc 0 T) {f : ℝ → ℂ}
    (hf : ∀ y ∈ Icc 0 T, stripWeight T m y * ‖f y‖ ≤ B) (z : ℂ) :
    stripWeight T m x * ‖stripLift T m x • z + stripGreen T m f x‖ ≤
      ‖z‖ + T / (2 * m) * B := by
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (stripWeight_pos T m x).le).trans ?_
  rw [mul_add]
  exact add_le_add (stripLift_data_weighted_le hT hm hx z) (stripGreen_weighted_le hT hm hx hf)

private theorem sinh_deriv_aux (x : ℝ) : HasDerivAt Real.sinh (Real.cosh x) x := by
  have hh := ((Real.hasDerivAt_exp x).sub (hasDerivAt_id' x).neg.exp).div_const 2
  rw [show Real.sinh = fun y => (Real.exp y - Real.exp (-y)) / 2 from funext Real.sinh_eq,
    Real.cosh_eq]
  simpa using hh

private theorem cosh_deriv_aux (x : ℝ) : HasDerivAt Real.cosh (Real.sinh x) x := by
  have hh := ((Real.hasDerivAt_exp x).add (hasDerivAt_id' x).neg.exp).div_const 2
  rw [show Real.cosh = fun y => (Real.exp y + Real.exp (-y)) / 2 from funext Real.cosh_eq,
    Real.sinh_eq]
  simpa [sub_eq_add_neg] using hh

/-- Two homogeneous solutions normalized to unit Wronskian. -/
def stripLeft (m x : ℝ) : ℝ := Real.sinh (m * x) / m

def stripRight (T m x : ℝ) : ℝ := stripLift T m (T - x)

def stripLeftD (m x : ℝ) : ℝ := Real.cosh (m * x)

def stripRightD (T m x : ℝ) : ℝ :=
  Real.cosh (m * (T - x)) * -m / Real.sinh (m * T)

theorem stripLeft_deriv {m : ℝ} (hm : 0 < m) (x : ℝ) :
    HasDerivAt (stripLeft m) (stripLeftD m x) x := by
  have hh := ((sinh_deriv_aux (m * x)).comp x ((hasDerivAt_id' x).const_mul m)).div_const m
  unfold stripLeft stripLeftD
  simpa [Function.comp_def, hm.ne'] using! hh

theorem stripLeftD_deriv {m : ℝ} (hm : 0 < m) (x : ℝ) :
    HasDerivAt (stripLeftD m) (m ^ 2 * stripLeft m x) x := by
  have hh := (cosh_deriv_aux (m * x)).comp x ((hasDerivAt_id' x).const_mul m)
  rw [show m ^ 2 * stripLeft m x = Real.sinh (m * x) * m by
    unfold stripLeft
    field_simp]
  unfold stripLeftD
  simpa [Function.comp_def] using! hh

theorem stripRight_deriv (T m x : ℝ) :
    HasDerivAt (stripRight T m) (stripRightD T m x) x := by
  have hh := ((sinh_deriv_aux (m * (T - x))).comp x
    (((hasDerivAt_id' x).const_sub T).const_mul m)).div_const (Real.sinh (m * T))
  unfold stripRight stripLift stripRightD
  simpa [Function.comp_def] using! hh

theorem stripRightD_deriv (T m x : ℝ) :
    HasDerivAt (stripRightD T m) (m ^ 2 * stripRight T m x) x := by
  have hh := (((cosh_deriv_aux (m * (T - x))).comp x
    (((hasDerivAt_id' x).const_sub T).const_mul m)).mul_const (-m)).div_const (Real.sinh (m * T))
  rw [show m ^ 2 * stripRight T m x =
    Real.sinh (m * (T - x)) * -m * -m / Real.sinh (m * T) by
      unfold stripRight stripLift
      ring]
  unfold stripRightD
  simpa [Function.comp_def] using! hh

theorem strip_wronskian {m T : ℝ} (hT : 0 < T) (hm : 0 < m) (x : ℝ) :
    stripRightD T m x * stripLeft m x - stripLeftD m x * stripRight T m x = -1 := by
  have hden := (sinh_pos_aux (mul_pos hm hT)).ne'
  have hsum := Real.sinh_add (m * x) (m * (T - x))
  rw [show m * x + m * (T - x) = m * T by ring] at hsum
  unfold stripRightD stripLeft stripLeftD stripRight stripLift
  field_simp
  linarith

/-- Split at the source point, so differentiating uses only the ordinary FTC. -/
def stripGreenFormula (T m : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  stripRight T m x • (∫ y in (0 : ℝ)..x, stripLeft m y • f y) +
  stripLeft m x • (∫ y in x..T, stripRight T m y • f y)

def stripGreenD (T m : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  stripRightD T m x • (∫ y in (0 : ℝ)..x, stripLeft m y • f y) +
  stripLeftD m x • (∫ y in x..T, stripRight T m y • f y)

theorem stripGreen_eq_formula {T x : ℝ} (m : ℝ) {f : ℝ → ℂ} (hf : Continuous f)
    (hx : x ∈ Icc 0 T) : stripGreen T m f x = stripGreenFormula T m f x := by
  have hc : Continuous (fun y => stripKernel T m x y • f y) := by
    unfold stripKernel stripLift
    fun_prop
  unfold stripGreen stripGreenFormula
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 x) (hc.intervalIntegrable x T),
    ← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul]
  apply congrArg₂ (· + ·)
  · apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hx.1] at hy
    simp only [stripKernel, stripRight, stripLeft, min_eq_right hy.2,
      max_eq_left hy.2, smul_smul, mul_comm]
  · apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hx.2] at hy
    simp only [stripKernel, stripRight, stripLeft, min_eq_left hy.1,
      max_eq_right hy.1, smul_smul]

private theorem strip_left_integral_deriv (m x : ℝ) {f : ℝ → ℂ} (hf : Continuous f) :
    HasDerivAt (fun u => ∫ y in (0 : ℝ)..u, stripLeft m y • f y) (stripLeft m x • f x) x := by
  have hc : Continuous (fun y => stripLeft m y • f y) := by
    unfold stripLeft
    fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

private theorem strip_right_integral_deriv (T m x : ℝ) {f : ℝ → ℂ} (hf : Continuous f) :
    HasDerivAt (fun u => ∫ y in u..T, stripRight T m y • f y)
      (-(stripRight T m x • f x)) x := by
  have hc : Continuous (fun y => stripRight T m y • f y) := by
    unfold stripRight stripLift
    fun_prop
  exact intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable x T)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem stripGreenFormula_deriv {m : ℝ} (hm : 0 < m) (T x : ℝ) {f : ℝ → ℂ}
    (hf : Continuous f) : HasDerivAt (stripGreenFormula T m f) (stripGreenD T m f x) x := by
  have hh := ((stripRight_deriv T m x).fun_smul (strip_left_integral_deriv m x hf)).fun_add
    ((stripLeft_deriv hm x).fun_smul (strip_right_integral_deriv T m x hf))
  rw [add_add_add_comm, smul_neg, smul_smul, smul_smul,
    mul_comm (stripRight T m x), add_neg_cancel, zero_add] at hh
  exact hh

theorem stripGreenD_deriv {m T : ℝ} (hT : 0 < T) (hm : 0 < m) (x : ℝ)
    {f : ℝ → ℂ} (hf : Continuous f) :
    HasDerivAt (stripGreenD T m f) (m ^ 2 • stripGreenFormula T m f x - f x) x := by
  have hh := ((stripRightD_deriv T m x).fun_smul (strip_left_integral_deriv m x hf)).fun_add
    ((stripLeftD_deriv hm x).fun_smul (strip_right_integral_deriv T m x hf))
  rw [add_add_add_comm, smul_neg, smul_smul, smul_smul, ← sub_eq_add_neg, ← sub_smul,
    strip_wronskian hT hm, neg_one_smul, ← smul_smul, ← smul_smul, ← smul_add,
    add_comm, ← sub_eq_add_neg] at hh
  exact hh

private theorem strip_extend {T : ℝ} (hT : 0 < T) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 T)) : ∃ g : ℝ → ℂ, Continuous g ∧ EqOn g f (Icc 0 T) := by
  refine ⟨f ∘ (fun x => max 0 (min T x)), hf.comp_continuous (by fun_prop) ?_, ?_⟩
  · intro x
    exact ⟨le_max_left _ _, max_le hT.le (min_le_left _ _)⟩
  · intro x hx
    simp only [Function.comp_apply, min_eq_right hx.2, max_eq_right hx.1]

/-- The integral, not a postulated inverse, is continuous, vanishes at
both ends and solves the inhomogeneous equation with the correct sign. -/
theorem stripGreen_solves {T m : ℝ} (hT : 0 < T) (hm : 0 < m)
    {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 T)) :
    ContinuousOn (stripGreen T m f) (Icc 0 T) ∧
    stripGreen T m f 0 = 0 ∧ stripGreen T m f T = 0 ∧
    ∀ x ∈ Ioo 0 T, HasDerivAt (stripGreen T m f) (deriv (stripGreen T m f) x) x ∧
      HasDerivAt (deriv (stripGreen T m f)) (m ^ 2 • stripGreen T m f x - f x) x := by
  obtain ⟨g, hg, hgf⟩ := strip_extend hT hf
  have heq : EqOn (stripGreen T m f) (stripGreenFormula T m g) (Icc 0 T) := by
    intro x hx
    rw [← stripGreen_eq_formula m hg hx]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hT.le] at hy
    simp only [hgf hy]
  have hd : ∀ x ∈ Ioo 0 T, HasDerivAt (stripGreen T m f) (stripGreenD T m g x) x := by
    intro x hx
    apply (stripGreenFormula_deriv hm T x hg).congr_of_eventuallyEq
    exact Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2)
      (fun _ hy => heq (Ioo_subset_Icc_self hy))
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hc : Continuous (stripGreenFormula T m g) := continuous_iff_continuousAt.mpr
      (fun x => (stripGreenFormula_deriv hm T x hg).continuousAt)
    exact hc.continuousOn.congr heq
  · rw [heq (left_mem_Icc.mpr hT.le)]
    simp [stripGreenFormula, stripLeft]
  · rw [heq (right_mem_Icc.mpr hT.le)]
    simp [stripGreenFormula, stripRight]
  · intro x hx
    refine ⟨(hd x hx).differentiableAt.hasDerivAt, ?_⟩
    rw [heq (Ioo_subset_Icc_self hx), ← hgf (Ioo_subset_Icc_self hx)]
    apply (stripGreenD_deriv hT hm x hg).congr_of_eventuallyEq
    exact Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) (fun y hy => (hd y hy).deriv)

/-- Exact sup norm of a single weighted Fourier coefficient. -/
def stripModeSup (T m : ℝ) (f : ℝ → ℂ) : ℝ :=
  sSup ((fun x => stripWeight T m x * ‖f x‖) '' Icc 0 T)

theorem stripModeSup_le {T m B : ℝ} (hT : 0 < T) {f : ℝ → ℂ}
    (hf : ∀ x ∈ Icc 0 T, stripWeight T m x * ‖f x‖ ≤ B) : stripModeSup T m f ≤ B := by
  apply csSup_le ((nonempty_Icc.mpr hT.le).image _)
  rintro _ ⟨x, hx, rfl⟩
  exact hf x hx

theorem le_stripModeSup {T x : ℝ} (m : ℝ) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 T)) (hx : x ∈ Icc 0 T) :
    stripWeight T m x * ‖f x‖ ≤ stripModeSup T m f := by
  have hc : Continuous (stripWeight T m) := by
    unfold stripWeight stripDepth
    fun_prop
  exact le_csSup (isCompact_Icc.bddAbove_image (hc.continuousOn.mul hf.norm)) ⟨x, hx, rfl⟩

theorem stripModeSup_nonneg {T : ℝ} (hT : 0 < T) (m : ℝ)
    {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 T)) : 0 ≤ stripModeSup T m f :=
  (mul_nonneg (stripWeight_pos T m 0).le (norm_nonneg _)).trans
    (le_stripModeSup m hf (left_mem_Icc.mpr hT.le))

theorem stripGreen_sup_le {T m : ℝ} (hT : 0 < T) (hm : 0 < m)
    {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 T)) :
    stripModeSup T m (stripGreen T m f) ≤ T / (2 * m) * stripModeSup T m f :=
  stripModeSup_le hT (fun _ hx =>
    stripGreen_weighted_le hT hm hx (fun _ hy => le_stripModeSup m hf hy))

theorem stripModeSup_mid {L : ℝ} (hL : 0 < L) (m : ℝ) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 (2 * L))) :
    Real.exp (m * L) * ‖f L‖ ≤ stripModeSup (2 * L) m f := by
  simpa only [stripWeight, stripDepth_middle] using
    le_stripModeSup m hf (show L ∈ Icc 0 (2 * L) from ⟨hL.le, by linarith⟩)

/-- Absolute Fourier frequency, including both signs of the integer mode. -/
def stripFreq (n : ℤ) : ℝ := n.natAbs

theorem stripFreq_eq (n : ℤ) : stripFreq n = |(n : ℝ)| := by
  unfold stripFreq
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

def stripBracket (n : ℤ) : ℝ := Real.sqrt (1 + stripFreq n ^ 2)

theorem stripBracket_nonneg (n : ℤ) : 0 ≤ stripBracket n := Real.sqrt_nonneg _

/-- The terms before squaring in the exact weighted column norm of PI525. -/
def stripColumn (T : ℝ) (s : ℕ) (f : ℤ → ℝ → ℂ) (n : ℤ) : ℝ :=
  stripBracket n ^ s * stripModeSup T (stripFreq n) (f n)

def stripB (T : ℝ) (s : ℕ) (f : ℤ → ℝ → ℂ) : Prop :=
  (∀ n, ContinuousOn (f n) (Icc 0 T)) ∧ Summable (fun n => stripColumn T s f n ^ 2)

def stripBNorm (T : ℝ) (s : ℕ) (f : ℤ → ℝ → ℂ) : ℝ :=
  Real.sqrt (∑' n, stripColumn T s f n ^ 2)

theorem stripColumn_nonneg {T : ℝ} (hT : 0 < T) (s : ℕ) {f : ℤ → ℝ → ℂ}
    (hf : ∀ n, ContinuousOn (f n) (Icc 0 T)) (n : ℤ) : 0 ≤ stripColumn T s f n :=
  mul_nonneg (pow_nonneg (stripBracket_nonneg n) s) (stripModeSup_nonneg hT _ (hf n))

/-- Comparison in ℓ² also proves membership, before passing to a norm inequality. -/
theorem strip_l2_bound {u v : ℤ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hu : Summable (fun n => u n ^ 2))
    (hv : ∀ n, 0 ≤ v n ∧ v n ≤ C * u n) :
    Summable (fun n => v n ^ 2) ∧
    Real.sqrt (∑' n, v n ^ 2) ≤ C * Real.sqrt (∑' n, u n ^ 2) := by
  have hsq : ∀ n, v n ^ 2 ≤ C ^ 2 * u n ^ 2 := by
    intro n
    rw [← mul_pow]
    exact pow_le_pow_left₀ (hv n).1 (hv n).2 _
  have hs := Summable.of_nonneg_of_le (fun n => sq_nonneg (v n)) hsq (hu.mul_left _)
  have hi := hs.tsum_le_tsum hsq (hu.mul_left _)
  rw [hu.tsum_mul_left] at hi
  refine ⟨hs, (Real.sqrt_le_sqrt hi).trans_eq ?_⟩
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC]

theorem stripB_bound {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C) {s t : ℕ}
    {f g : ℤ → ℝ → ℂ} (hf : stripB T s f) (hg : ∀ n, ContinuousOn (g n) (Icc 0 T))
    (hcol : ∀ n, stripColumn T t g n ≤ C * stripColumn T s f n) :
    stripB T t g ∧ stripBNorm T t g ≤ C * stripBNorm T s f := by
  have h := strip_l2_bound hC hf.2 (v := stripColumn T t g)
    (fun n => ⟨stripColumn_nonneg hT t hg n, hcol n⟩)
  exact ⟨⟨hg, h.1⟩, h.2⟩

/-- Full bandwidth of the middle trace, including the infinite series. -/
theorem stripB_middle {L : ℝ} (hL : 0 < L) {s : ℕ} {f : ℤ → ℝ → ℂ}
    (hf : stripB (2 * L) s f) :
    Summable (fun n => (stripBracket n ^ s * (Real.exp (stripFreq n * L) * ‖f n L‖)) ^ 2) ∧
    Real.sqrt (∑' n, (stripBracket n ^ s * (Real.exp (stripFreq n * L) * ‖f n L‖)) ^ 2) ≤
      stripBNorm (2 * L) s f := by
  let v := fun n => stripBracket n ^ s * (Real.exp (stripFreq n * L) * ‖f n L‖)
  have h := strip_l2_bound (C := 1) (by norm_num) hf.2 (v := v) (by
    intro n
    rw [one_mul]
    have hp := pow_nonneg (stripBracket_nonneg n) s
    exact ⟨mul_nonneg hp (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)),
      mul_le_mul_of_nonneg_left (stripModeSup_mid hL _ (hf.1 n)) hp⟩)
  rw [one_mul] at h
  exact h

/-- Modes strictly above the cutoff K. The zero frequency is never inverted. -/
def stripHighGreen (T : ℝ) (K : ℕ) (f : ℤ → ℝ → ℂ) (n : ℤ) : ℝ → ℂ :=
  if K < n.natAbs then stripGreen T (stripFreq n) (f n) else 0

theorem strip_high_freq {K : ℕ} {n : ℤ} (hn : K < n.natAbs) :
    (K : ℝ) + 1 ≤ stripFreq n := by
  rw [← Nat.cast_add_one]
  exact Nat.cast_le.mpr hn

theorem strip_high_pos {K : ℕ} {n : ℤ} (hn : K < n.natAbs) : 0 < stripFreq n :=
  lt_of_lt_of_le (by positivity) (strip_high_freq hn)

theorem stripHighGreen_continuous {T : ℝ} (hT : 0 < T) (K : ℕ)
    {f : ℤ → ℝ → ℂ} (hf : ∀ n, ContinuousOn (f n) (Icc 0 T)) (n : ℤ) :
    ContinuousOn (stripHighGreen T K f n) (Icc 0 T) := by
  unfold stripHighGreen
  split
  · next hn => exact (stripGreen_solves hT (strip_high_pos hn) (hf n)).1
  · exact continuousOn_const

theorem stripHighGreen_column {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C) (K s t : ℕ)
    {f : ℤ → ℝ → ℂ} (hf : ∀ n, ContinuousOn (f n) (Icc 0 T))
    (hscale : ∀ n : ℤ, K < n.natAbs →
      stripBracket n ^ t * (T / (2 * stripFreq n)) ≤ C * stripBracket n ^ s)
    (n : ℤ) : stripColumn T t (stripHighGreen T K f) n ≤ C * stripColumn T s f n := by
  have hb := stripModeSup_nonneg hT (stripFreq n) (hf n)
  have hp := pow_nonneg (stripBracket_nonneg n) t
  by_cases hn : K < n.natAbs
  · unfold stripColumn
    rw [stripHighGreen, if_pos hn]
    refine (mul_le_mul_of_nonneg_left (stripGreen_sup_le hT (strip_high_pos hn) (hf n))
      hp).trans ?_
    rw [← mul_assoc, ← mul_assoc C]
    exact mul_le_mul_of_nonneg_right (hscale n hn) hb
  · refine le_trans ?_ (mul_nonneg hC (stripColumn_nonneg hT s hf n))
    unfold stripColumn
    rw [stripHighGreen, if_neg hn]
    exact mul_nonpos_of_nonneg_of_nonpos hp (stripModeSup_le hT (by simp))

/-- Uniform one-derivative gain for the high-frequency Dirichlet inverse. -/
theorem stripHighGreen_gain {T : ℝ} (hT : 0 < T) (K : ℕ) {s : ℕ}
    {f : ℤ → ℝ → ℂ} (hf : stripB T s f) :
    stripB T (s + 1) (stripHighGreen T K f) ∧
    stripBNorm T (s + 1) (stripHighGreen T K f) ≤ T * stripBNorm T s f := by
  apply stripB_bound hT hT.le hf (stripHighGreen_continuous hT K hf.1)
  apply stripHighGreen_column hT hT.le K s (s + 1) hf.1
  intro n hn
  have hm := strip_high_pos hn
  have ho : 1 ≤ stripFreq n := le_trans (by simp) (strip_high_freq hn)
  have hbr : stripBracket n ≤ 2 * stripFreq n := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith⟩
  have hmul : stripBracket n * (T / (2 * stripFreq n)) ≤ T := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left hbr hT.le
  rw [pow_succ, mul_assoc, mul_comm T]
  exact mul_le_mul_of_nonneg_left hmul (pow_nonneg (stripBracket_nonneg n) s)

/-- The small factor at fixed Sobolev exponent is exactly T/(2(K+1)). -/
theorem stripHighGreen_bound {T : ℝ} (hT : 0 < T) (K : ℕ) {s : ℕ}
    {f : ℤ → ℝ → ℂ} (hf : stripB T s f) :
    stripB T s (stripHighGreen T K f) ∧
    stripBNorm T s (stripHighGreen T K f) ≤
      T / (2 * ((K : ℝ) + 1)) * stripBNorm T s f := by
  have hc : 0 ≤ T / (2 * ((K : ℝ) + 1)) := by positivity
  apply stripB_bound hT hc hf (stripHighGreen_continuous hT K hf.1)
  apply stripHighGreen_column hT hc K s s hf.1
  intro n hn
  rw [mul_comm (stripBracket n ^ s)]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (stripBracket_nonneg n) s)
  exact div_le_div_of_nonneg_left hT.le (by positivity)
    (mul_le_mul_of_nonneg_left (strip_high_freq hn) (by norm_num))

/-- Harmonic extension of the high-mode outer data. -/
def stripHighLift (T : ℝ) (K : ℕ) (z : ℤ → ℂ) (n : ℤ) : ℝ → ℂ :=
  if K < n.natAbs then fun x => stripLift T (stripFreq n) x • z n else 0

theorem stripHighLift_bound {T : ℝ} (hT : 0 < T) (K : ℕ) {s : ℕ} (z : ℤ → ℂ)
    (hz : Summable (fun n => (stripBracket n ^ s * ‖z n‖) ^ 2)) :
    stripB T s (stripHighLift T K z) ∧
    stripBNorm T s (stripHighLift T K z) ≤
      Real.sqrt (∑' n, (stripBracket n ^ s * ‖z n‖) ^ 2) := by
  have hc : ∀ n, ContinuousOn (stripHighLift T K z n) (Icc 0 T) := by
    intro n
    unfold stripHighLift
    split
    · unfold stripLift
      fun_prop
    · exact continuousOn_const
  have h := strip_l2_bound (C := 1) (by norm_num) hz
    (v := stripColumn T s (stripHighLift T K z)) (by
      intro n
      refine ⟨stripColumn_nonneg hT s hc n, ?_⟩
      rw [one_mul]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (stripBracket_nonneg n) s)
      apply stripModeSup_le hT
      intro x hx
      unfold stripHighLift
      split
      · next hn => exact stripLift_data_weighted_le hT (strip_high_pos hn) hx (z n)
      · simp)
  rw [one_mul] at h
  exact ⟨⟨hc, h.1⟩, h.2⟩

/-- High-mode right hand side of (3), with the source supplied before inversion. -/
def stripHighRHS (T : ℝ) (K : ℕ) (z : ℤ → ℂ) (f : ℤ → ℝ → ℂ)
    (n : ℤ) (x : ℝ) : ℂ := stripHighLift T K z n x + stripHighGreen T K f n x

theorem stripHighRHS_sup_le {T : ℝ} (hT : 0 < T) (K : ℕ) (z : ℤ → ℂ)
    {f : ℤ → ℝ → ℂ} (hf : ∀ n, ContinuousOn (f n) (Icc 0 T))
    {n : ℤ} (hn : K < n.natAbs) :
    stripModeSup T (stripFreq n) (stripHighRHS T K z f n) ≤
      ‖z n‖ + T / (2 * stripFreq n) * stripModeSup T (stripFreq n) (f n) := by
  apply stripModeSup_le hT
  intro x hx
  rw [stripHighRHS, stripHighGreen, stripHighLift, if_pos hn, if_pos hn]
  exact stripGreen_lift_weighted_le hT (strip_high_pos hn) hx
    (fun _ hy => le_stripModeSup _ (hf n) hy) _

/-- The entire high-mode output of (3) belongs to the exact strip space. -/
theorem stripHighRHS_bound {T : ℝ} (hT : 0 < T) (K : ℕ) {s : ℕ} (z : ℤ → ℂ)
    (hz : Summable (fun n => (stripBracket n ^ (s + 1) * ‖z n‖) ^ 2))
    {f : ℤ → ℝ → ℂ} (hf : stripB T s f) :
    stripB T (s + 1) (stripHighRHS T K z f) ∧
    stripBNorm T (s + 1) (stripHighRHS T K z f) ^ 2 ≤
      2 * (∑' n, (stripBracket n ^ (s + 1) * ‖z n‖) ^ 2) +
      2 * T ^ 2 * stripBNorm T s f ^ 2 := by
  obtain ⟨hL, hl⟩ := stripHighLift_bound hT K z hz
  obtain ⟨hG, hg⟩ := stripHighGreen_gain hT K hf
  have hc : ∀ n, ContinuousOn (stripHighRHS T K z f n) (Icc 0 T) :=
    fun n => (hL.1 n).add (hG.1 n)
  let a := stripColumn T (s + 1) (stripHighLift T K z)
  let b := stripColumn T (s + 1) (stripHighGreen T K f)
  let c := stripColumn T (s + 1) (stripHighRHS T K z f)
  have hsq : ∀ n, c n ^ 2 ≤ 2 * a n ^ 2 + 2 * b n ^ 2 := by
    intro n
    have hsup : stripModeSup T (stripFreq n) (stripHighRHS T K z f n) ≤
        stripModeSup T (stripFreq n) (stripHighLift T K z n) +
        stripModeSup T (stripFreq n) (stripHighGreen T K f n) := by
      apply stripModeSup_le hT
      intro x hx
      unfold stripHighRHS
      refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (stripWeight_pos _ _ _).le).trans ?_
      rw [mul_add]
      exact add_le_add (le_stripModeSup _ (hL.1 n) hx) (le_stripModeSup _ (hG.1 n) hx)
    have hadd : c n ≤ a n + b n := by
      unfold c a b stripColumn
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left hsup (pow_nonneg (stripBracket_nonneg n) _)
    refine (pow_le_pow_left₀ (stripColumn_nonneg hT _ hc n) hadd 2).trans ?_
    nlinarith [sq_nonneg (a n - b n)]
  have hsum := (hL.2.mul_left 2).add (hG.2.mul_left 2)
  have hsc := Summable.of_nonneg_of_le (fun n => sq_nonneg (c n)) hsq hsum
  have hts := hsc.tsum_le_tsum hsq hsum
  rw [(hL.2.mul_left 2).tsum_add (hG.2.mul_left 2), hL.2.tsum_mul_left,
    hG.2.tsum_mul_left] at hts
  refine ⟨⟨hc, hsc⟩, ?_⟩
  have hl2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hl 2
  have hg2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hg 2
  unfold stripBNorm at hl2 hg2 ⊢
  rw [Real.sq_sqrt (tsum_nonneg (fun n => sq_nonneg _)),
    Real.sq_sqrt (tsum_nonneg (fun n => sq_nonneg _))] at hl2
  rw [Real.sq_sqrt (tsum_nonneg (fun n => sq_nonneg _)), mul_pow] at hg2
  rw [Real.sq_sqrt (tsum_nonneg (fun n => sq_nonneg _)), mul_assoc 2 (T ^ 2)]
  exact hts.trans (add_le_add (mul_le_mul_of_nonneg_left hl2 (by norm_num))
    (mul_le_mul_of_nonneg_left hg2 (by norm_num)))

/-- A potential independent of the angle preserves Fourier frequencies. -/
def stripRadial (c : ℝ → ℝ) (f : ℤ → ℝ → ℂ) (n : ℤ) (x : ℝ) : ℂ := c x • f n x

theorem stripRadial_bound {T C : ℝ} (hT : 0 < T) {c : ℝ → ℝ}
    (hc : ContinuousOn c (Icc 0 T)) (hb : ∀ x ∈ Icc 0 T, |c x| ≤ C)
    {s : ℕ} {f : ℤ → ℝ → ℂ} (hf : stripB T s f) :
    stripB T s (stripRadial c f) ∧
    stripBNorm T s (stripRadial c f) ≤ C * stripBNorm T s f := by
  have hC := (abs_nonneg _).trans (hb 0 (left_mem_Icc.mpr hT.le))
  apply stripB_bound hT hC hf (fun n => hc.smul (hf.1 n))
  intro n
  unfold stripColumn
  rw [mul_left_comm C]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (stripBracket_nonneg n) s)
  apply stripModeSup_le hT
  intro x hx
  change stripWeight T (stripFreq n) x * ‖c x • f n x‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, mul_left_comm]
  exact mul_le_mul (hb x hx) (le_stripModeSup _ (hf.1 n) hx)
    (mul_nonneg (stripWeight_pos _ _ _).le (norm_nonneg _)) hC

/-- The small norm of G₍>₎ C₀ at the unperturbed geometry. -/
theorem stripHighGreen_radial {T C : ℝ} (hT : 0 < T) (K : ℕ) {c : ℝ → ℝ}
    (hc : ContinuousOn c (Icc 0 T)) (hb : ∀ x ∈ Icc 0 T, |c x| ≤ C)
    {s : ℕ} {f : ℤ → ℝ → ℂ} (hf : stripB T s f) :
    stripB T s (stripHighGreen T K (stripRadial c f)) ∧
    stripBNorm T s (stripHighGreen T K (stripRadial c f)) ≤
      T * C / (2 * ((K : ℝ) + 1)) * stripBNorm T s f := by
  obtain ⟨hu, hu'⟩ := stripRadial_bound hT hc hb hf
  obtain ⟨hv, hv'⟩ := stripHighGreen_bound hT K hu
  refine ⟨hv, (hv'.trans (mul_le_mul_of_nonneg_left hu' (by positivity))).trans_eq ?_⟩
  ring

theorem strip_exists_cutoff (T C : ℝ) :
    ∃ K : ℕ, T * C / (2 * ((K : ℝ) + 1)) < 1 / 4 := by
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * T * C)
  refine ⟨K, (div_lt_iff₀ (by positivity)).mpr ?_⟩
  linarith

private theorem strip_wronskian_const {T m : ℝ} {a b : ℝ → ℝ} {u v : ℝ → ℂ}
    (ha : ∀ x, HasDerivAt a (b x) x)
    (hb : ∀ x, HasDerivAt b (m ^ 2 * a x) x)
    (hu : ∀ x ∈ Ioo 0 T, HasDerivAt u (v x) x)
    (hv : ∀ x ∈ Ioo 0 T, HasDerivAt v (m ^ 2 • u x) x)
    {x y : ℝ} (hx : x ∈ Ioo 0 T) (hy : y ∈ Ioo 0 T) :
    b x • u x - a x • v x = b y • u y - a y • v y := by
  let W := fun t => b t • u t - a t • v t
  have hw : ∀ t ∈ Ioo 0 T, HasDerivAt W 0 t := by
    intro t ht
    have hh := ((hb t).fun_smul (hu t ht)).fun_sub ((ha t).fun_smul (hv t ht))
    rw [smul_smul, mul_comm (a t), add_comm (b t • v t), sub_self] at hh
    exact hh
  have hle := Convex.norm_image_sub_le_of_norm_deriv_le (f := W) (C := 0)
    (fun t ht => (hw t ht).differentiableAt)
    (fun t ht => by rw [(hw t ht).deriv, norm_zero])
    (convex_Ioo 0 T) hy hx
  rw [zero_mul] at hle
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))

/-- No endpoint derivative of u is needed to prove uniqueness. -/
theorem strip_homogeneous_unique {T m : ℝ} (hT : 0 < T) (hm : 0 < m)
    {u v : ℝ → ℂ} (hc : ContinuousOn u (Icc 0 T)) (h0 : u 0 = 0) (ht : u T = 0)
    (hu : ∀ x ∈ Ioo 0 T, HasDerivAt u (v x) x)
    (hv : ∀ x ∈ Ioo 0 T, HasDerivAt v (m ^ 2 • u x) x) :
    ∀ x ∈ Icc 0 T, u x = 0 := by
  have hy : T / 2 ∈ Ioo 0 T := ⟨by linarith, by linarith⟩
  let y := T / 2
  let p := stripLeftD m y • u y - stripLeft m y • v y
  let q := stripRightD T m y • u y - stripRight T m y • v y
  let g := fun x => stripRight T m x • p - stripLeft m x • q
  have hg : Continuous g := by
    unfold g stripLeft stripRight stripLift
    fun_prop
  have he : EqOn u g (Ioo 0 T) := by
    intro x hx
    have hp : stripLeftD m x • u x - stripLeft m x • v x = p :=
      strip_wronskian_const (stripLeft_deriv hm) (stripLeftD_deriv hm) hu hv hx hy
    have hq : stripRightD T m x • u x - stripRight T m x • v x = q :=
      strip_wronskian_const (stripRight_deriv T m) (stripRightD_deriv T m) hu hv hx hy
    have hw : stripRight T m x * stripLeftD m x - stripLeft m x * stripRightD T m x = 1 := by
      linarith [strip_wronskian hT hm x]
    unfold g
    rw [← hp, ← hq, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul,
      mul_comm (stripRight T m x) (stripLeft m x), sub_sub_sub_cancel_right, ← sub_smul,
      hw, one_smul]
  obtain ⟨w, hw, hwu⟩ := strip_extend hT hc
  have hwe := (hwu.mono Ioo_subset_Icc_self |>.trans he).closure hw hg
  rw [closure_Ioo hT.ne] at hwe
  have hub := hwu.symm.trans hwe
  have hp : p = 0 := by
    have hh := hub (left_mem_Icc.mpr hT.le)
    simpa [h0, g, stripLeft, stripRight, stripLift_right hT hm] using hh.symm
  have hq : q = 0 := by
    have hh := hub (right_mem_Icc.mpr hT.le)
    have hA : stripLeft m T ≠ 0 := (div_pos (sinh_pos_aux (mul_pos hm hT)) hm).ne'
    simpa [ht, g, hp, smul_eq_zero, hA] using hh.symm
  intro x hx
  rw [hub hx]
  simp [g, hp, hq]

/-- The zero-trace Green representation holds for every classical mode,
even when its first derivative is specified only on the open interval. -/
theorem stripGreen_representation {T m : ℝ} (hT : 0 < T) (hm : 0 < m)
    {u v f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 T))
    (hc : ContinuousOn u (Icc 0 T)) (h0 : u 0 = 0) (ht : u T = 0)
    (hu : ∀ x ∈ Ioo 0 T, HasDerivAt u (v x) x)
    (hv : ∀ x ∈ Ioo 0 T, HasDerivAt v (m ^ 2 • u x - f x) x) :
    EqOn u (stripGreen T m f) (Icc 0 T) := by
  obtain ⟨hG, hG0, hGt, hGd⟩ := stripGreen_solves hT hm hf
  intro x hx
  apply sub_eq_zero.mp
  refine strip_homogeneous_unique hT hm (u := fun t => u t - stripGreen T m f t)
    (v := fun t => v t - deriv (stripGreen T m f) t) (hc.sub hG) ?_ ?_ ?_ ?_ x hx
  · simp [h0, hG0]
  · simp [ht, hGt]
  · exact fun t ht' => (hu t ht').fun_sub (hGd t ht').1
  · intro t ht'
    have hh := (hv t ht').fun_sub (hGd t ht').2
    rw [sub_sub_sub_cancel_right, ← smul_sub] at hh
    exact hh

def stripLiftD (T m x : ℝ) : ℝ := Real.cosh (m * x) * m / Real.sinh (m * T)

theorem stripLift_deriv (T m x : ℝ) :
    HasDerivAt (stripLift T m) (stripLiftD T m x) x := by
  have hh := ((sinh_deriv_aux (m * x)).comp x
    ((hasDerivAt_id' x).const_mul m)).div_const (Real.sinh (m * T))
  unfold stripLift stripLiftD
  simpa [Function.comp_def] using! hh

theorem stripLiftD_deriv (T m x : ℝ) :
    HasDerivAt (stripLiftD T m) (m ^ 2 * stripLift T m x) x := by
  have hh := (((cosh_deriv_aux (m * x)).comp x
    ((hasDerivAt_id' x).const_mul m)).mul_const m).div_const (Real.sinh (m * T))
  rw [show m ^ 2 * stripLift T m x = Real.sinh (m * x) * m * m / Real.sinh (m * T) by
    unfold stripLift
    ring]
  unfold stripLiftD
  simpa [Function.comp_def] using! hh

/-- Representation of a physical classical mode with arbitrary outer trace. -/
theorem strip_mode_eq_lift_add_Green {T m : ℝ} (hT : 0 < T) (hm : 0 < m)
    {u v f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 T))
    (hc : ContinuousOn u (Icc 0 T)) (h0 : u 0 = 0)
    (hu : ∀ x ∈ Ioo 0 T, HasDerivAt u (v x) x)
    (hv : ∀ x ∈ Ioo 0 T, HasDerivAt v (m ^ 2 • u x - f x) x)
    {x : ℝ} (hx : x ∈ Icc 0 T) :
    u x = stripLift T m x • u T + stripGreen T m f x := by
  rw [add_comm, ← sub_eq_iff_eq_add]
  have hL : Continuous (stripLift T m) :=
    continuous_iff_continuousAt.mpr (fun t => (stripLift_deriv T m t).continuousAt)
  refine stripGreen_representation hT hm hf
    (u := fun t => u t - stripLift T m t • u T)
    (v := fun t => v t - stripLiftD T m t • u T)
    (hc.sub (hL.continuousOn.smul continuousOn_const)) ?_ ?_ ?_ ?_ hx
  · simp [h0]
  · simp [stripLift_right hT hm]
  · exact fun t ht => (hu t ht).fun_sub ((stripLift_deriv T m t).smul_const (u T))
  · intro t ht
    have hh := (hv t ht).fun_sub ((stripLiftD_deriv T m t).smul_const (u T))
    rw [sub_right_comm, ← smul_smul, ← smul_sub] at hh
    exact hh

/-- Equation (3) on each nonzero mode follows from the one-dimensional
differential equation, without imposing any weighted estimate on the solution. -/
theorem stripHighRHS_representation {T : ℝ} (hT : 0 < T) (K : ℕ)
    {u v f : ℤ → ℝ → ℂ} (hf : ∀ n, ContinuousOn (f n) (Icc 0 T))
    (hc : ∀ n, ContinuousOn (u n) (Icc 0 T)) (h0 : ∀ n, u n 0 = 0)
    (hu : ∀ n : ℤ, K < n.natAbs → ∀ x ∈ Ioo 0 T, HasDerivAt (u n) (v n x) x)
    (hv : ∀ n : ℤ, K < n.natAbs → ∀ x ∈ Ioo 0 T,
      HasDerivAt (v n) (stripFreq n ^ 2 • u n x - f n x) x)
    (n : ℤ) (x : ℝ) (hx : x ∈ Icc 0 T) :
    (if K < n.natAbs then u n x else 0) =
      stripHighRHS T K (fun j => u j T) f n x := by
  by_cases hn : K < n.natAbs
  · simpa only [stripHighRHS, stripHighLift, stripHighGreen, if_pos hn] using
      strip_mode_eq_lift_add_Green hT (strip_high_pos hn) (hf n) (hc n) (h0 n)
        (hu n hn) (hv n hn) hx
  · simp [stripHighRHS, stripHighLift, stripHighGreen, hn]

/-- Unweighted squared norm in x of one Fourier coefficient. -/
def stripMass (T : ℝ) (u : ℝ → ℂ) : ℝ := ∫ x in (0 : ℝ)..T, ‖u x‖ ^ 2

theorem stripMass_nonneg {T : ℝ} (hT : 0 < T) (u : ℝ → ℂ) : 0 ≤ stripMass T u :=
  intervalIntegral.integral_nonneg hT.le (fun _ _ => sq_nonneg _)

private theorem strip_energy_pointwise (m : ℝ) (u v f : ℂ) :
    m ^ 4 * ‖u‖ ^ 2 - ‖f‖ ^ 2 ≤
      2 * m ^ 2 * (inner ℝ u (m ^ 2 • u - f) + inner ℝ v v) := by
  rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have h := sq_nonneg (‖m ^ 2 • u - f‖)
  rw [norm_sub_sq_real, real_inner_smul_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg
    (sq_nonneg _)] at h
  nlinarith [mul_nonneg (sq_nonneg m) (sq_nonneg ‖v‖)]

private theorem strip_energy {T m : ℝ} (hT : 0 < T)
    {u v f : ℝ → ℂ} (hf : Continuous f)
    (h0 : u 0 = 0) (ht : u T = 0)
    (hu : ∀ x, HasDerivAt u (v x) x)
    (hv : ∀ x, HasDerivAt v (m ^ 2 • u x - f x) x) :
    m ^ 4 * stripMass T u ≤ stripMass T f := by
  have hcu : Continuous u := continuous_iff_continuousAt.mpr (fun x => (hu x).continuousAt)
  have hcv : Continuous v := continuous_iff_continuousAt.mpr (fun x => (hv x).continuousAt)
  let H := fun x => inner ℝ (u x) (v x)
  let D := fun x => inner ℝ (u x) (m ^ 2 • u x - f x) + inner ℝ (v x) (v x)
  have hD : Continuous D := by unfold D; fun_prop
  have hH : Continuous H := by unfold H; fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hH.continuousOn
    (f' := D) (fun x _ => (hu x).inner ℝ (hv x)) (hD.intervalIntegrable 0 T)
  have hu2 : Continuous (fun x => m ^ 4 * ‖u x‖ ^ 2) := by fun_prop
  have hf2 : Continuous (fun x => ‖f x‖ ^ 2) := by fun_prop
  have hD2 : Continuous (fun x => 2 * m ^ 2 * D x) := by fun_prop
  have hle := intervalIntegral.integral_mono_on (μ := volume) hT.le
    ((hu2.sub hf2).intervalIntegrable 0 T) (hD2.intervalIntegrable 0 T)
    (fun x _ => strip_energy_pointwise m (u x) (v x) (f x))
  rw [intervalIntegral.integral_sub (hu2.intervalIntegrable 0 T) (hf2.intervalIntegrable 0 T),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hi] at hle
  simpa [H, h0, ht, sub_nonpos, stripMass] using hle

theorem stripMass_congr {T : ℝ} (hT : 0 < T) {u v : ℝ → ℂ}
    (he : EqOn u v (Icc 0 T)) : stripMass T u = stripMass T v := by
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hT.le] at ht
  simp only [he ht]

/-- An energy estimate with the sharp frequency power, using continuity
only on the closed strip. The derivative data at the endpoints are generated
by the split integral and need not be imposed on the input. -/
theorem stripGreen_mass {T m : ℝ} (hT : 0 < T) (hm : 0 < m)
    {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 T)) :
    m ^ 4 * stripMass T (stripGreen T m f) ≤ stripMass T f := by
  obtain ⟨g, hg, hgf⟩ := strip_extend hT hf
  have heq : EqOn (stripGreen T m f) (stripGreenFormula T m g) (Icc 0 T) := by
    intro x hx
    rw [← stripGreen_eq_formula m hg hx]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hT.le] at hy
    simp only [hgf hy]
  rw [stripMass_congr hT heq, ← stripMass_congr hT hgf]
  refine strip_energy hT hg ?_ ?_ (fun x => stripGreenFormula_deriv hm T x hg)
    (fun x => stripGreenD_deriv hT hm x hg)
  · simp [stripGreenFormula, stripLeft]
  · simp [stripGreenFormula, stripRight]

/-- Squared unweighted estimate summed over all signed modes. -/
theorem stripHighGreen_mass {T : ℝ} (hT : 0 < T) (K : ℕ) {f : ℤ → ℝ → ℂ}
    (hf : ∀ n, ContinuousOn (f n) (Icc 0 T))
    (hs : Summable (fun n => stripMass T (f n))) :
    Summable (fun n => stripMass T (stripHighGreen T K f n)) ∧
    ((K : ℝ) + 1) ^ 4 * (∑' n, stripMass T (stripHighGreen T K f n)) ≤
      ∑' n, stripMass T (f n) := by
  have hp : 0 < ((K : ℝ) + 1) ^ 4 := by positivity
  have hb : ∀ n, ((K : ℝ) + 1) ^ 4 * stripMass T (stripHighGreen T K f n) ≤
      stripMass T (f n) := by
    intro n
    unfold stripHighGreen
    split
    · next hn =>
        exact (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (strip_high_freq hn) 4)
          (stripMass_nonneg hT _)).trans (stripGreen_mass hT (strip_high_pos hn) (hf n))
    · simpa [stripMass] using stripMass_nonneg hT (f n)
  have hsm := Summable.of_nonneg_of_le
    (fun n => mul_nonneg hp.le (stripMass_nonneg hT (stripHighGreen T K f n))) hb hs
  have hle := hsm.tsum_le_tsum hb hs
  rw [tsum_mul_left] at hle
  have hs' := hsm.mul_left (((K : ℝ) + 1) ^ 4)⁻¹
  refine ⟨?_, hle⟩
  simpa only [inv_mul_cancel_left₀ hp.ne'] using hs'

/-- Zero unweighted mass implies equality at every point, not just almost everywhere. -/
theorem stripMass_zero {T : ℝ} (hT : 0 < T) {u : ℝ → ℂ}
    (hu : ContinuousOn u (Icc 0 T)) (h : stripMass T u ≤ 0) :
    ∀ x ∈ Icc 0 T, u x = 0 := by
  intro x hx
  by_contra hne
  have hp : 0 < stripMass T u :=
    intervalIntegral.integral_pos hT (hu.norm.pow 2) (fun _ _ => sq_nonneg _)
      ⟨x, hx, pow_pos (norm_pos_iff.mpr hne) 2⟩
  exact h.not_gt hp

/-- Unweighted comparison principle for the difference between two
high-mode solutions. The source estimate is expressed in total Fourier mass
and is independent of the weighted regularity of either candidate. -/
theorem stripHighGreen_difference_zero {T : ℝ} (hT : 0 < T) (K : ℕ)
    {C : ℝ} (hC : C ^ 2 < ((K : ℝ) + 1) ^ 4)
    {u f : ℤ → ℝ → ℂ} (hc : ∀ n, ContinuousOn (u n) (Icc 0 T))
    (hf : ∀ n, ContinuousOn (f n) (Icc 0 T))
    (hs : Summable (fun n => stripMass T (f n)))
    (he : ∀ n, EqOn (u n) (stripHighGreen T K f n) (Icc 0 T))
    (hb : (∑' n, stripMass T (f n)) ≤ C ^ 2 * (∑' n, stripMass T (u n))) :
    ∀ n, ∀ x ∈ Icc 0 T, u n x = 0 := by
  have hfun : (fun n => stripMass T (u n)) =
      (fun n => stripMass T (stripHighGreen T K f n)) :=
    funext (fun n => stripMass_congr hT (he n))
  obtain ⟨hsm, hle⟩ := stripHighGreen_mass hT K hf hs
  rw [← hfun] at hsm hle
  have hsum : (∑' n, stripMass T (u n)) ≤ 0 := by
    by_contra! hpos
    exact (mul_lt_mul_of_pos_right hC hpos).not_ge (hle.trans hb)
  intro n
  exact stripMass_zero hT (hc n)
    ((hsm.le_tsum n (fun i _ => stripMass_nonneg hT (u i))).trans hsum)

/-! ### Scalar convolution estimates for the exact weighted Fourier columns -/

private theorem strip_cauchy {u v w : ℤ → ℝ} (hu : ∀ n, 0 ≤ u n)
    (hv : ∀ n, 0 ≤ v n) (hw : ∀ n, 0 ≤ w n) (su : Summable u) (sv : Summable v)
    (hb : ∀ n, w n ^ 2 ≤ u n * v n) :
    Summable w ∧ (∑' n, w n) ^ 2 ≤ (∑' n, u n) * ∑' n, v n := by
  have hs : ∀ S : Finset ℤ, ∑ n ∈ S, w n ≤ Real.sqrt ((∑' n, u n) * ∑' n, v n) := by
    intro S
    apply Real.le_sqrt_of_sq_le
    refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S
      (fun i _ => hu i) (fun i _ => hv i) (fun i _ => hb i)).trans ?_
    exact mul_le_mul (su.sum_le_tsum S (fun i _ => hu i)) (sv.sum_le_tsum S (fun i _ => hv i))
      (Finset.sum_nonneg (fun i _ => hv i)) (tsum_nonneg hu)
  have hsum := summable_of_sum_le (f := w) hw hs
  refine ⟨hsum, ?_⟩
  exact (pow_le_pow_left₀ (tsum_nonneg hw) (hsum.tsum_le_of_sum_le hs) 2).trans_eq
    (Real.sq_sqrt (mul_nonneg (tsum_nonneg hu) (tsum_nonneg hv)))

theorem stripBracket_one_le (n : ℤ) : 1 ≤ stripBracket n :=
  Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (stripFreq n)])

theorem stripBracket_sq (n : ℤ) : stripBracket n ^ 2 = 1 + (n : ℝ) ^ 2 := by
  unfold stripBracket
  rw [Real.sq_sqrt (by positivity), stripFreq_eq, sq_abs]

private theorem strip_summable_inv_bracket :
    Summable (fun n => 1 / stripBracket n ^ 2) := by
  have h : Summable (fun n : ℤ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_int_pow.mpr (by norm_num)
  have hd : Summable (fun n : ℤ => if n = 0 then (1 : ℝ) else 0) :=
    (hasSum_ite_eq 0 (1 : ℝ)).summable
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ (h.add hd)
  intro n
  rw [stripBracket_sq]
  by_cases hn : n = 0
  · simp [hn]
  · have hne : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    simp only [hn, if_false, add_zero]
    exact one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_left zero_le_one)

private def stripEmbedConstant : ℝ := Real.sqrt (∑' n, 1 / stripBracket n ^ 2) + 1

private theorem strip_embed_positive : 0 < stripEmbedConstant := by
  unfold stripEmbedConstant
  positivity

private theorem strip_embed_bound {s : ℕ} (hs : 1 ≤ s) {a : ℤ → ℝ}
    (ha : ∀ n, 0 ≤ a n) (h : Summable (fun n => (stripBracket n ^ s * a n) ^ 2)) :
    Summable a ∧ (∑' n, a n) ^ 2 ≤
      stripEmbedConstant ^ 2 * ∑' n, (stripBracket n ^ s * a n) ^ 2 := by
  have hi : ∀ n, a n ^ 2 ≤ (1 / stripBracket n ^ 2) * (stripBracket n ^ s * a n) ^ 2 := by
    intro n
    have hp := stripBracket_one_le n
    have hpos : 0 < stripBracket n := lt_of_lt_of_le zero_lt_one hp
    have hpow : stripBracket n ≤ stripBracket n ^ s := by
      simpa using (pow_le_pow_right₀ hp hs)
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), mul_comm, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hpos.le (ha n))
      (mul_le_mul_of_nonneg_right hpow (ha n)) 2
  obtain ⟨hsum, hi'⟩ := strip_cauchy (fun _ => by positivity) (fun _ => sq_nonneg _)
    ha strip_summable_inv_bracket h hi
  have hp : (∑' n, 1 / stripBracket n ^ 2) ≤ stripEmbedConstant ^ 2 := by
    unfold stripEmbedConstant
    exact (Real.sqrt_le_iff.mp (le_add_of_nonneg_right zero_le_one)).2
  exact ⟨hsum, hi'.trans (mul_le_mul_of_nonneg_right hp (tsum_nonneg (fun _ => sq_nonneg _)))⟩

theorem strip_summable_of_weighted {s : ℕ} (hs : 1 ≤ s) {a : ℤ → ℝ}
    (ha : ∀ n, 0 ≤ a n) (h : Summable (fun n => (stripBracket n ^ s * a n) ^ 2)) :
    Summable a := (strip_embed_bound hs ha h).1

theorem strip_summable_convolution {a b : ℤ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hb : ∀ n, 0 ≤ b n) (hsa : Summable a) (hsb : Summable b) (n : ℤ) :
    Summable (fun k => a k * b (n - k)) :=
  Summable.of_nonneg_of_le (fun k => mul_nonneg (ha k) (hb (n - k)))
    (fun k => mul_le_mul_of_nonneg_left (hsb.le_tsum _ (fun j _ => hb j)) (ha k))
    (hsa.mul_right _)

/-- Scalar Young inequality on the signed integers. Both the outer and
inner sums are shown to converge before any change of summation order. -/
theorem strip_young_one_two {a b : ℤ → ℝ} (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (sa : Summable a) (sb : Summable (fun n => b n ^ 2)) :
    (∀ n, Summable (fun k => a k * b (n - k))) ∧
    Summable (fun n => (∑' k, a k * b (n - k)) ^ 2) ∧
    (∑' n, (∑' k, a k * b (n - k)) ^ 2) ≤
      (∑' k, a k) ^ 2 * ∑' i, b i ^ 2 := by
  let F : ℤ × ℤ → ℝ := fun p => a p.1 * b (p.2 - p.1) ^ 2
  have hF : 0 ≤ F := fun p => mul_nonneg (ha p.1) (sq_nonneg _)
  have he : ∀ j, (∑' n, F (j, n)) = a j * ∑' i, b i ^ 2 := by
    intro j
    change (∑' n, a j * b (n - j) ^ 2) = _
    rw [tsum_mul_left, ← (Equiv.subRight j).tsum_eq (fun i => b i ^ 2)]
    rfl
  have sF : Summable F := by
    apply (summable_prod_of_nonneg hF).mpr
    constructor
    · intro j
      exact (((Equiv.subRight j).summable_iff.mpr sb).mul_left (a j))
    · simp_rw [he]
      exact sa.mul_right _
  have sG : Summable (fun p : ℤ × ℤ => F (p.2, p.1)) :=
    (Equiv.prodComm ℤ ℤ).summable_iff.mpr sF
  obtain ⟨sr, ss⟩ := (summable_prod_of_nonneg
    (f := fun p : ℤ × ℤ => F (p.2, p.1)) (fun p => hF (p.2, p.1))).mp sG
  have hj : ∀ n, Summable (fun k => a k * b (n - k)) ∧
      (∑' k, a k * b (n - k)) ^ 2 ≤ (∑' j, a j) * ∑' k, F (k, n) := by
    intro n
    apply strip_cauchy ha (fun k => hF (k, n))
      (fun k => mul_nonneg (ha k) (hb (n - k))) sa (sr n)
    intro j
    unfold F
    exact le_of_eq (by ring)
  have hs := Summable.of_nonneg_of_le (fun n => sq_nonneg (∑' k, a k * b (n - k)))
    (fun n => (hj n).2) (ss.mul_left _)
  refine ⟨fun n => (hj n).1, hs, ?_⟩
  refine (hs.tsum_le_tsum (fun n => (hj n).2) (ss.mul_left _)).trans_eq ?_
  have hx : (∑' n, ∑' k, F (k, n)) = ∑' k, ∑' n, F (k, n) := by
    exact Summable.tsum_comm (f := fun k n => F (k, n)) sF
  rw [tsum_mul_left, hx]
  simp_rw [he]
  rw [tsum_mul_right]
  ring

theorem stripBracket_pow_sub_le (s : ℕ) (n k : ℤ) :
    stripBracket n ^ s ≤
      4 ^ s * (stripBracket k ^ s + stripBracket (n - k) ^ s) := by
  have hsub : stripFreq n ≤ stripFreq k + stripFreq (n - k) := by
    rw [stripFreq_eq, stripFreq_eq, stripFreq_eq, Int.cast_sub]
    simpa using abs_add_le (k : ℝ) ((n : ℝ) - (k : ℝ))
  have hfreq : ∀ i, stripFreq i ≤ stripBracket i := by
    intro i
    apply Real.le_sqrt_of_sq_le
    exact le_add_of_nonneg_left zero_le_one
  have hhead : stripBracket n ≤ 1 + stripFreq n := by
    have hp : 0 ≤ stripFreq n := by rw [stripFreq_eq]; exact abs_nonneg _
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hp : stripBracket n ≤ 4 * max (stripBracket k) (stripBracket (n - k)) := by
    linarith [stripBracket_one_le k, hfreq k, hfreq (n - k),
      le_max_left (stripBracket k) (stripBracket (n - k)),
      le_max_right (stripBracket k) (stripBracket (n - k))]
  refine (pow_le_pow_left₀ (stripBracket_nonneg n) hp s).trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total (stripBracket k) (stripBracket (n - k)) with h | h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (pow_nonneg (stripBracket_nonneg k) s)
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (pow_nonneg (stripBracket_nonneg _) s)

private theorem strip_young_majorization {s : ℕ} {a b : ℤ → ℝ}
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) (sa : Summable a) (sb : Summable b)
    (hX : ∀ n, Summable (fun k => a k * (stripBracket (n - k) ^ s * b (n - k))))
    (hY : ∀ n, Summable (fun k => b k * (stripBracket (n - k) ^ s * a (n - k))))
    (n : ℤ) :
    stripBracket n ^ s * (∑' k, a k * b (n - k)) ≤
      4 ^ s * ((∑' k, a k * (stripBracket (n - k) ^ s * b (n - k))) +
        ∑' k, b k * (stripBracket (n - k) ^ s * a (n - k))) := by
  let Y := fun k => b k * (stripBracket (n - k) ^ s * a (n - k))
  have sy : Summable (fun k => Y (n - k)) := (Equiv.subLeft n).summable_iff.mpr (hY n)
  have ey : (∑' k, Y (n - k)) = ∑' k, Y k := (Equiv.subLeft n).tsum_eq Y
  rw [← ey, ← (hX n).tsum_add sy, ← tsum_mul_left, ← tsum_mul_left]
  apply ((strip_summable_convolution ha hb sa sb n).mul_left _).tsum_le_tsum _
    (((hX n).add sy).mul_left _)
  intro k
  unfold Y
  rw [sub_sub_cancel]
  refine (mul_le_mul_of_nonneg_right (stripBracket_pow_sub_le s n k)
    (mul_nonneg (ha k) (hb (n - k)))).trans_eq ?_
  ring

private theorem strip_young_combine {u v w : ℤ → ℝ} {c A B : ℝ}
    (hc : 0 ≤ c) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : Summable (fun n => u n ^ 2)) (hv : Summable (fun n => v n ^ 2))
    (hu' : (∑' n, u n ^ 2) ≤ stripEmbedConstant ^ 2 * A * B)
    (hv' : (∑' n, v n ^ 2) ≤ stripEmbedConstant ^ 2 * B * A)
    (hw : ∀ n, 0 ≤ w n ∧ w n ≤ c * (u n + v n)) :
    Summable (fun n => w n ^ 2) ∧
    Real.sqrt (∑' n, w n ^ 2) ≤
      2 * c * stripEmbedConstant * Real.sqrt A * Real.sqrt B := by
  have hp := strip_embed_positive
  have hs : ∀ n, w n ^ 2 ≤ 2 * c ^ 2 * (u n ^ 2 + v n ^ 2) := by
    intro n
    refine (pow_le_pow_left₀ (hw n).1 (hw n).2 2).trans ?_
    rw [mul_pow, mul_comm 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (u n - v n)]) (sq_nonneg c)
  have hsum := Summable.of_nonneg_of_le (fun n => sq_nonneg (w n)) hs ((hu.add hv).mul_left _)
  have hle := hsum.tsum_le_tsum hs ((hu.add hv).mul_left _)
  rw [tsum_mul_left, hu.tsum_add hv] at hle
  refine ⟨hsum, Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩⟩
  refine (hle.trans (mul_le_mul_of_nonneg_left (add_le_add hu' hv') (by positivity))).trans_eq ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]
  ring

/-- Weighted Young estimate with an explicit constant. Its hypotheses
give the summability of each convolution term as well as that of the output. -/
theorem strip_weighted_young (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℤ → ℝ, (∀ n, 0 ≤ a n) → (∀ n, 0 ≤ b n) →
      Summable (fun n => (stripBracket n ^ s * a n) ^ 2) →
      Summable (fun n => (stripBracket n ^ s * b n) ^ 2) →
      Summable (fun n => (stripBracket n ^ s * (∑' k, a k * b (n - k))) ^ 2) ∧
      Real.sqrt (∑' n, (stripBracket n ^ s * (∑' k, a k * b (n - k))) ^ 2) ≤
        C * Real.sqrt (∑' n, (stripBracket n ^ s * a n) ^ 2) *
        Real.sqrt (∑' n, (stripBracket n ^ s * b n) ^ 2) := by
  have hp := strip_embed_positive
  refine ⟨2 * 4 ^ s * stripEmbedConstant, by positivity, ?_⟩
  intro a b ha hb hsa hsb
  obtain ⟨sa, ea⟩ := strip_embed_bound hs ha hsa
  obtain ⟨sb, eb⟩ := strip_embed_bound hs hb hsb
  obtain ⟨hX, sX, eX⟩ := strip_young_one_two ha
    (fun k => mul_nonneg (pow_nonneg (stripBracket_nonneg k) s) (hb k)) sa hsb
  obtain ⟨hY, sY, eY⟩ := strip_young_one_two hb
    (fun k => mul_nonneg (pow_nonneg (stripBracket_nonneg k) s) (ha k)) sb hsa
  have pa : 0 ≤ (∑' n, (stripBracket n ^ s * a n) ^ 2) := tsum_nonneg (fun _ => sq_nonneg _)
  have pb : 0 ≤ (∑' n, (stripBracket n ^ s * b n) ^ 2) := tsum_nonneg (fun _ => sq_nonneg _)
  apply strip_young_combine (c := 4 ^ s) (by positivity) pa pb sX sY
    (eX.trans (mul_le_mul_of_nonneg_right ea pb))
    (eY.trans (mul_le_mul_of_nonneg_right eb pa))
  intro n
  exact ⟨mul_nonneg (pow_nonneg (stripBracket_nonneg n) s)
    (tsum_nonneg (fun k => mul_nonneg (ha k) (hb (n - k)))),
    strip_young_majorization ha hb sa sb hX hY n⟩

/-! ### Unweighted comparison from a Fourier multiplier

Uniformly square-summable columns are enough. No summability with an
exponential weight is used on the physical side of the comparison.
-/

/-- An unweighted bound by a square-summable scalar sequence. -/
def stripUniformSq (T : ℝ) (u : ℤ → ℝ → ℂ) : Prop :=
  (∀ n, ContinuousOn (u n) (Icc 0 T)) ∧
  ∃ b : ℤ → ℝ, (∀ n, 0 ≤ b n) ∧ Summable (fun n => b n ^ 2) ∧
    ∀ n, ∀ x ∈ Icc 0 T, ‖u n x‖ ≤ b n

theorem stripWeight_ge_one_of_nonneg {T m x : ℝ} (hm : 0 ≤ m) (hx : x ∈ Icc 0 T) :
    1 ≤ stripWeight T m x :=
  Real.one_le_exp_iff.mpr (mul_nonneg hm (stripDepth_nonneg hx))

theorem stripB_uniformSq {T : ℝ} (hT : 0 < T) {s : ℕ} {u : ℤ → ℝ → ℂ}
    (hu : stripB T s u) : stripUniformSq T u := by
  refine ⟨hu.1, stripColumn T s u, stripColumn_nonneg hT s hu.1, hu.2, ?_⟩
  intro n x hx
  have hp : 0 ≤ stripFreq n := by rw [stripFreq_eq]; exact abs_nonneg _
  have hle : ‖u n x‖ ≤ stripModeSup T (stripFreq n) (u n) :=
    (le_mul_of_one_le_left (norm_nonneg _) (stripWeight_ge_one_of_nonneg hp hx)).trans
      (le_stripModeSup _ (hu.1 n) hx)
  exact hle.trans (le_mul_of_one_le_left (stripModeSup_nonneg hT _ (hu.1 n))
    (one_le_pow₀ (stripBracket_one_le n)))

theorem stripUniformSq.sub {T : ℝ} {u v : ℤ → ℝ → ℂ}
    (hu : stripUniformSq T u) (hv : stripUniformSq T v) :
    stripUniformSq T (fun n x => u n x - v n x) := by
  obtain ⟨hcu, a, ha, sa, hba⟩ := hu
  obtain ⟨hcv, b, hb, sb, hbb⟩ := hv
  refine ⟨fun n => (hcu n).sub (hcv n), fun n => a n + b n,
    fun n => add_nonneg (ha n) (hb n), ?_,
    fun n x hx => (norm_sub_le _ _).trans (add_le_add (hba n x hx) (hbb n x hx))⟩
  exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun n => by nlinarith [sq_nonneg (a n - b n)]) ((sa.add sb).mul_left 2)

theorem stripUniformSq.add {T : ℝ} {u v : ℤ → ℝ → ℂ}
    (hu : stripUniformSq T u) (hv : stripUniformSq T v) :
    stripUniformSq T (fun n x => u n x + v n x) := by
  obtain ⟨hcu, a, ha, sa, hba⟩ := hu
  obtain ⟨hcv, b, hb, sb, hbb⟩ := hv
  refine ⟨fun n => (hcu n).add (hcv n), fun n => a n + b n,
    fun n => add_nonneg (ha n) (hb n), ?_,
    fun n x hx => (norm_add_le _ _).trans (add_le_add (hba n x hx) (hbb n x hx))⟩
  exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun n => by nlinarith [sq_nonneg (a n - b n)]) ((sa.add sb).mul_left 2)

def stripPointMass (u : ℤ → ℝ → ℂ) (x : ℝ) : ℝ := ∑' n, ‖u n x‖ ^ 2

theorem stripUniformSq.pointwise {T x : ℝ} {u : ℤ → ℝ → ℂ}
    (hu : stripUniformSq T u) (hx : x ∈ Icc 0 T) :
    Summable (fun n => ‖u n x‖ ^ 2) := by
  obtain ⟨_, b, _, sb, hb⟩ := hu
  exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun n => pow_le_pow_left₀ (norm_nonneg _) (hb n x hx) _) sb

theorem stripUniformSq.mass_continuous {T : ℝ} {u : ℤ → ℝ → ℂ}
    (hu : stripUniformSq T u) : ContinuousOn (stripPointMass u) (Icc 0 T) := by
  obtain ⟨hc, b, _, sb, hb⟩ := hu
  apply continuousOn_tsum (fun n => (hc n).norm.pow 2) sb
  intro n x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hb n x hx) _

theorem stripUniformSq.mass_interchange {T : ℝ} (hT : 0 < T) {u : ℤ → ℝ → ℂ}
    (hu : stripUniformSq T u) :
    HasSum (fun n => stripMass T (u n)) (∫ x in (0 : ℝ)..T, stripPointMass u x) := by
  have hp : ∀ {x : ℝ}, x ∈ Icc 0 T → Summable (fun n => ‖u n x‖ ^ 2) := fun hx => hu.pointwise hx
  obtain ⟨hc, b, _, sb, hb⟩ := hu
  have hsub : Set.uIoc 0 T ⊆ Icc 0 T := by
    rw [uIoc_of_le hT.le]
    exact Ioc_subset_Icc_self
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := fun n x => ‖u n x‖ ^ 2) (fun n _ => b n ^ 2) ?_ ?_ ?_ ?_ ?_
  · exact fun n => (((hc n).norm.pow 2).mono hsub).aestronglyMeasurable measurableSet_uIoc
  · intro n
    apply ae_of_all
    intro x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb n x (hsub hx)) _
  · exact ae_of_all _ (fun _ _ => sb)
  · exact intervalIntegrable_const
  · exact ae_of_all _ (fun _ hx => (hp (hsub hx)).hasSum)

/-- Angular multiplication written on signed Fourier coefficients. -/
def stripAngularProduct (c u : ℤ → ℝ → ℂ) (n : ℤ) (x : ℝ) : ℂ :=
  ∑' j, c j x * u (n - j) x

/-- Pointwise ℓ² bound for the angular multiplier and preservation of
uniform square summability of the columns. -/
theorem stripAngularProduct_pointmass {T : ℝ} {c u : ℤ → ℝ → ℂ} {a : ℤ → ℝ}
    (hc : ∀ j, ContinuousOn (c j) (Icc 0 T)) (ha : ∀ j, 0 ≤ a j) (sa : Summable a)
    (hb : ∀ j, ∀ x ∈ Icc 0 T, ‖c j x‖ ≤ a j) (hu : stripUniformSq T u) :
    stripUniformSq T (stripAngularProduct c u) ∧
    ∀ x ∈ Icc 0 T, stripPointMass (stripAngularProduct c u) x ≤
      (∑' j, a j) ^ 2 * stripPointMass u x := by
  have hbnd : ∀ (b : ℤ → ℝ) (x : ℝ), x ∈ Icc 0 T →
      (∀ k, ‖u k x‖ ≤ b k) → ∀ n j, ‖c j x * u (n - j) x‖ ≤ a j * b (n - j) := by
    intro b x hx hux n j
    rw [norm_mul]
    exact mul_le_mul (hb j x hx) (hux _) (norm_nonneg _) (ha j)
  have hnorm : ∀ (b : ℤ → ℝ) (x : ℝ), x ∈ Icc 0 T →
      (∀ k, ‖u k x‖ ≤ b k) → ∀ n, Summable (fun j => a j * b (n - j)) →
      ‖stripAngularProduct c u n x‖ ≤ ∑' j, a j * b (n - j) := by
    intro b x hx hux n hs
    have hjs := Summable.of_nonneg_of_le (fun j => norm_nonneg _) (hbnd b x hx hux n) hs
    exact (norm_tsum_le_tsum_norm hjs).trans (hjs.tsum_le_tsum (hbnd b x hx hux n) hs)
  have hmem : stripUniformSq T (stripAngularProduct c u) := by
    obtain ⟨hcu, b, pb, sb, hub⟩ := hu
    obtain ⟨sr, ss, _⟩ := strip_young_one_two ha pb sa sb
    refine ⟨?_, fun n => ∑' j, a j * b (n - j),
      fun n => tsum_nonneg (fun j => mul_nonneg (ha j) (pb (n - j))), ss, ?_⟩
    · intro n
      exact continuousOn_tsum (fun j => (hc j).mul (hcu (n - j))) (sr n)
        (fun j x hx => hbnd b x hx (fun k => hub k x hx) n j)
    · exact fun n x hx => hnorm b x hx (fun k => hub k x hx) n (sr n)
  refine ⟨hmem, ?_⟩
  intro x hx
  obtain ⟨sr, ss, hle⟩ := strip_young_one_two ha (fun k => norm_nonneg (u k x))
    sa (hu.pointwise hx)
  exact ((hmem.pointwise hx).tsum_le_tsum
    (fun n => pow_le_pow_left₀ (norm_nonneg _) (hnorm (fun k => ‖u k x‖) x hx
      (fun k => le_rfl) n (sr n)) 2) ss).trans hle

/-- The source estimate follows from the Fourier coefficients of the
potential, without imposing an energy bound as a premise. -/
theorem stripAngularProduct_mass {T : ℝ} (hT : 0 < T) {c u : ℤ → ℝ → ℂ} {a : ℤ → ℝ}
    (hc : ∀ j, ContinuousOn (c j) (Icc 0 T)) (ha : ∀ j, 0 ≤ a j) (sa : Summable a)
    (hb : ∀ j, ∀ x ∈ Icc 0 T, ‖c j x‖ ≤ a j) (hu : stripUniformSq T u) :
    stripUniformSq T (stripAngularProduct c u) ∧
    (∑' n, stripMass T (stripAngularProduct c u n)) ≤
      (∑' j, a j) ^ 2 * ∑' n, stripMass T (u n) := by
  obtain ⟨hm, hp⟩ := stripAngularProduct_pointmass hc ha sa hb hu
  refine ⟨hm, ?_⟩
  rw [(stripUniformSq.mass_interchange hT hm).tsum_eq,
    (stripUniformSq.mass_interchange hT hu).tsum_eq, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hT.le
    (hm.mass_continuous.intervalIntegrable_of_Icc hT.le)
    ((continuousOn_const.mul hu.mass_continuous).intervalIntegrable_of_Icc hT.le) hp

/-- The difference equation has no nonzero solution when the cutoff is
sufficiently large relative to an ℓ¹ majorant of the potential. -/
theorem stripAngularProduct_unique {T : ℝ} (hT : 0 < T) (K : ℕ)
    {c u : ℤ → ℝ → ℂ} {a : ℤ → ℝ}
    (hc : ∀ j, ContinuousOn (c j) (Icc 0 T)) (ha : ∀ j, 0 ≤ a j) (sa : Summable a)
    (hb : ∀ j, ∀ x ∈ Icc 0 T, ‖c j x‖ ≤ a j) (hu : stripUniformSq T u)
    (hK : (∑' j, a j) ^ 2 < ((K : ℝ) + 1) ^ 4)
    (he : ∀ n, EqOn (u n) (stripHighGreen T K (stripAngularProduct c u) n) (Icc 0 T)) :
    ∀ n, ∀ x ∈ Icc 0 T, u n x = 0 := by
  obtain ⟨hm, hle⟩ := stripAngularProduct_mass hT hc ha sa hb hu
  exact stripHighGreen_difference_zero hT K hK hu.1 hm.1
    (stripUniformSq.mass_interchange hT hm).summable he hle

def stripMajorant (T : ℝ) (c : ℤ → ℝ → ℂ) (n : ℤ) : ℝ :=
  stripModeSup T (stripFreq n) (c n)

theorem stripB_majorant {T : ℝ} (hT : 0 < T) {s : ℕ} (hs : 1 ≤ s)
    {c : ℤ → ℝ → ℂ} (hc : stripB T s c) :
    (∀ j, 0 ≤ stripMajorant T c j) ∧ Summable (stripMajorant T c) ∧
    ∀ j, ∀ x ∈ Icc 0 T, ‖c j x‖ ≤ stripMajorant T c j := by
  have hp : ∀ j, 0 ≤ stripMajorant T c j := fun j => stripModeSup_nonneg hT _ (hc.1 j)
  refine ⟨hp, strip_summable_of_weighted hs hp hc.2, ?_⟩
  intro j x hx
  have hf : 0 ≤ stripFreq j := by rw [stripFreq_eq]; exact abs_nonneg _
  exact (le_mul_of_one_le_left (norm_nonneg _) (stripWeight_ge_one_of_nonneg hf hx)).trans
    (le_stripModeSup _ (hc.1 j) hx)

theorem stripGreen_sub {T : ℝ} (hT : 0 < T) (m : ℝ) {f g : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T)) (x : ℝ) :
    stripGreen T m f x - stripGreen T m g x =
    stripGreen T m (fun y => f y - g y) x := by
  have hk : Continuous (stripKernel T m x) := by
    unfold stripKernel stripLift
    fun_prop
  unfold stripGreen
  rw [← intervalIntegral.integral_sub
    ((hk.continuousOn.smul hf).intervalIntegrable_of_Icc hT.le)
    ((hk.continuousOn.smul hg).intervalIntegrable_of_Icc hT.le)]
  simp only [smul_sub]

theorem stripHighRHS_sub {T : ℝ} (hT : 0 < T) (K : ℕ) (z : ℤ → ℂ)
    {f g : ℤ → ℝ → ℂ} (hf : ∀ n, ContinuousOn (f n) (Icc 0 T))
    (hg : ∀ n, ContinuousOn (g n) (Icc 0 T)) (n : ℤ) (x : ℝ) :
    stripHighRHS T K z f n x - stripHighRHS T K z g n x =
    stripHighGreen T K (fun j y => f j y - g j y) n x := by
  rw [stripHighRHS, stripHighRHS, add_sub_add_left_eq_sub]
  by_cases hn : K < n.natAbs
  · simp only [stripHighGreen, if_pos hn]
    exact stripGreen_sub hT _ (hf n) (hg n) x
  · simp [stripHighGreen, hn]

private theorem stripAngularProduct_summable {T : ℝ} {c u : ℤ → ℝ → ℂ} {a : ℤ → ℝ}
    (ha : ∀ j, 0 ≤ a j) (sa : Summable a)
    (hb : ∀ j, ∀ x ∈ Icc 0 T, ‖c j x‖ ≤ a j) (hu : stripUniformSq T u)
    (n : ℤ) {x : ℝ} (hx : x ∈ Icc 0 T) :
    Summable (fun j => c j x * u (n - j) x) := by
  have h := (strip_young_one_two ha (fun k => norm_nonneg (u k x))
    sa (hu.pointwise hx)).1 n
  apply Summable.of_norm_bounded h
  intro j
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hb j x hx) (norm_nonneg _)

/-- Comparison of two representations with the same outer datum and
low modes. This includes a physical column without any assumed exponential decay. -/
theorem stripHighRHS_identify {T : ℝ} (hT : 0 < T) (K : ℕ) {s : ℕ} (hs : 1 ≤ s)
    (z : ℤ → ℂ) {c u v low : ℤ → ℝ → ℂ} (hc : stripB T s c)
    (hu : stripUniformSq T u) (hv : stripUniformSq T v)
    (hl : stripUniformSq T low)
    (hK : (∑' j, stripMajorant T c j) ^ 2 < ((K : ℝ) + 1) ^ 4)
    (heu : ∀ n, EqOn (u n)
      (stripHighRHS T K z (stripAngularProduct c (fun j x => low j x + u j x)) n) (Icc 0 T))
    (hev : ∀ n, EqOn (v n)
      (stripHighRHS T K z (stripAngularProduct c (fun j x => low j x + v j x)) n) (Icc 0 T)) :
    ∀ n, EqOn (u n) (v n) (Icc 0 T) := by
  obtain ⟨ha, sa, hb⟩ := stripB_majorant hT hs hc
  have hU := hl.add hu
  have hV := hl.add hv
  have hfu := (stripAngularProduct_pointmass hc.1 ha sa hb hU).1
  have hfv := (stripAngularProduct_pointmass hc.1 ha sa hb hV).1
  have he : ∀ n, EqOn (fun x => u n x - v n x)
      (stripHighGreen T K (stripAngularProduct c (fun j x => u j x - v j x)) n) (Icc 0 T) := by
    intro n x hx
    change u n x - v n x = _
    rw [heu n hx, hev n hx, stripHighRHS_sub hT K z hfu.1 hfv.1]
    by_cases hn : K < n.natAbs
    · simp only [stripHighGreen, if_pos hn]
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le hT.le] at hy
      have su := stripAngularProduct_summable ha sa hb hU n hy
      have sv := stripAngularProduct_summable ha sa hb hV n hy
      simp only [stripAngularProduct]
      rw [← su.tsum_sub sv]
      simp only [← mul_sub, add_sub_add_left_eq_sub]
    · simp [stripHighGreen, hn]
  intro n x hx
  exact sub_eq_zero.mp (stripAngularProduct_unique hT K hc.1 ha sa hb (hu.sub hv) hK he n x hx)

/-- Simultaneous choice of K for the radial part in the weighted space
and every potential in an entire bounded ball in the unweighted comparison. -/
theorem strip_uniform_cutoff {T B : ℝ} (hT : 0 < T) (hB : 0 ≤ B) (M : ℝ) :
    ∃ K : ℕ, T * B / (2 * ((K : ℝ) + 1)) < 1 / 4 ∧
      ∀ (s : ℕ), 1 ≤ s → ∀ c : ℤ → ℝ → ℂ, stripB T s c → stripBNorm T s c ≤ M →
        (∑' j, stripMajorant T c j) ^ 2 < ((K : ℝ) + 1) ^ 4 := by
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * T * B + stripEmbedConstant ^ 2 * M ^ 2)
  refine ⟨K, (div_lt_iff₀ (by positivity)).mpr ?_, ?_⟩
  · linarith [mul_nonneg (sq_nonneg stripEmbedConstant) (sq_nonneg M)]
  intro s hs c hc hm
  have hp := (stripB_majorant hT hs hc).1
  have he := (strip_embed_bound hs hp hc.2).2
  have hnorm := pow_le_pow_left₀ (Real.sqrt_nonneg _) hm 2
  rw [Real.sq_sqrt (tsum_nonneg (fun _ => sq_nonneg _))] at hnorm
  refine (he.trans (mul_le_mul_of_nonneg_left hnorm (sq_nonneg _))).trans_lt ?_
  have hk1 : 1 ≤ (K : ℝ) + 1 := by simp
  have hk4 : (K : ℝ) + 1 ≤ ((K : ℝ) + 1) ^ 4 := by
    simpa only [pow_one] using pow_le_pow_right₀ hk1 (show 1 ≤ (4 : ℕ) by norm_num)
  exact lt_of_lt_of_le (by linarith [mul_nonneg hT.le hB]) hk4

/-- One-coordinate Sobolev bound for a primitive with zero initial trace. -/
theorem strip_primitive_sq {T x : ℝ} (hT : 0 < T) (hx : x ∈ Icc 0 T)
    {v : ℝ → ℂ} (hv : IntervalIntegrable v volume 0 T)
    (hv2 : IntervalIntegrable (fun t => ‖v t‖ ^ 2) volume 0 T) :
    ‖∫ t in (0 : ℝ)..x, v t‖ ^ 2 ≤ T * stripMass T v := by
  let r := ‖∫ t in (0 : ℝ)..x, v t‖
  have hr : 0 ≤ r := norm_nonneg _
  have hb : r ≤ ∫ t in (0 : ℝ)..T, ‖v t‖ := (intervalIntegral.norm_integral_le_integral_norm
    hx.1).trans (intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
      (ae_of_all _ (fun _ => norm_nonneg _)) hv.norm)
  have hir : IntervalIntegrable (fun _ => r ^ 2) volume 0 T := intervalIntegrable_const
  have hle := intervalIntegral.integral_mono_on hT.le (hv.norm.const_mul (2 * T * r))
    (hir.add (hv2.const_mul (T ^ 2)))
    (fun t _ => by nlinarith [sq_nonneg (r - T * ‖v t‖)])
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    hir (hv2.const_mul _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, sub_zero, smul_eq_mul] at hle
  have hh := (mul_le_mul_of_nonneg_left hb (show 0 ≤ 2 * T * r by positivity)).trans hle
  change r ^ 2 ≤ T * ∫ t in (0 : ℝ)..T, ‖v t‖ ^ 2
  apply le_of_mul_le_mul_left _ hT
  linarith

/-- An H¹ family with zero left trace supplies the unweighted comparison
space directly. Only the primitive identity and finite derivative energy
are used. -/
theorem stripUniformSq_of_primitive {T : ℝ} (hT : 0 < T) {u v : ℤ → ℝ → ℂ}
    (hu : ∀ n, ContinuousOn (u n) (Icc 0 T))
    (hv : ∀ n, IntervalIntegrable (v n) volume 0 T)
    (hv2 : ∀ n, IntervalIntegrable (fun t => ‖v n t‖ ^ 2) volume 0 T)
    (he : ∀ n, ∀ x ∈ Icc 0 T, u n x = ∫ t in (0 : ℝ)..x, v n t)
    (hs : Summable (fun n => stripMass T (v n))) :
    stripUniformSq T u := by
  refine ⟨hu, fun n => Real.sqrt (T * stripMass T (v n)), fun _ => Real.sqrt_nonneg _, ?_, ?_⟩
  · exact (hs.mul_left T).congr (fun n =>
      (Real.sq_sqrt (mul_nonneg hT.le (stripMass_nonneg hT (v n)))).symm)
  · intro n x hx
    rw [he n x hx]
    exact Real.le_sqrt_of_sq_le (strip_primitive_sq hT hx (hv n) (hv2 n))

/-- Finite low-mode changes do not affect strip regularity. -/
theorem stripB_of_high {T : ℝ} (K : ℕ) {s : ℕ} {u v : ℤ → ℝ → ℂ}
    (hc : ∀ n, ContinuousOn (u n) (Icc 0 T)) (hv : stripB T s v)
    (he : ∀ n : ℤ, K < n.natAbs → EqOn (u n) (v n) (Icc 0 T)) :
    stripB T s u := by
  let d := fun n => stripColumn T s u n ^ 2 - stripColumn T s v n ^ 2
  have hd : Summable d := by
    apply summable_of_ne_finset_zero (s := Finset.Icc (-(K : ℤ)) K)
    intro n hn
    have hnk : K < n.natAbs := by
      by_contra! hkn
      have hk : |n| ≤ (K : ℤ) := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast hkn
      exact hn (Finset.mem_Icc.mpr (abs_le.mp hk))
    have him : (fun x => stripWeight T (stripFreq n) x * ‖u n x‖) '' Icc 0 T =
        (fun x => stripWeight T (stripFreq n) x * ‖v n x‖) '' Icc 0 T := by
      apply Set.EqOn.image_eq
      intro x hx
      simp only [he n hnk hx]
    unfold d stripColumn stripModeSup
    rw [him, sub_self]
  exact ⟨hc, (hd.add hv.2).congr (fun n => sub_add_cancel _ _)⟩

def stripUpper (K : ℕ) (u : ℤ → ℝ → ℂ) (n : ℤ) (x : ℝ) : ℂ :=
  if K < n.natAbs then u n x else 0

def stripLower (K : ℕ) (u : ℤ → ℝ → ℂ) (n : ℤ) (x : ℝ) : ℂ :=
  if K < n.natAbs then 0 else u n x

theorem stripUniformSq.project {T : ℝ} (K : ℕ) {u : ℤ → ℝ → ℂ}
    (hu : stripUniformSq T u) :
    stripUniformSq T (stripUpper K u) ∧ stripUniformSq T (stripLower K u) := by
  obtain ⟨hc, b, hb, sb, hbu⟩ := hu
  constructor
  · refine ⟨?_, b, hb, sb, ?_⟩
    · intro n
      unfold stripUpper
      by_cases hn : K < n.natAbs
      · simpa only [if_pos hn] using hc n
      · simp only [if_neg hn]
        exact continuousOn_const
    · intro n x hx
      unfold stripUpper
      split
      · exact hbu n x hx
      · simpa only [norm_zero] using hb n
  · refine ⟨?_, b, hb, sb, ?_⟩
    · intro n
      unfold stripLower
      by_cases hn : K < n.natAbs
      · simp only [if_pos hn]
        exact continuousOn_const
      · simpa only [if_neg hn] using hc n
    · intro n x hx
      unfold stripLower
      split
      · simpa only [norm_zero] using hb n
      · exact hbu n x hx

/-- Identification in §1.2, from the real-column differential equation.
The only weighted solution used is the artificial high-mode fixed point.
The physical column is initially controlled in the unweighted space. -/
theorem strip_recover_band {T : ℝ} (hT : 0 < T) (K : ℕ) {s : ℕ} (hs : 1 ≤ s)
    {c u du w : ℤ → ℝ → ℂ} (hc : stripB T s c) (hu : stripUniformSq T u)
    (hK : (∑' j, stripMajorant T c j) ^ 2 < ((K : ℝ) + 1) ^ 4)
    (h0 : ∀ n, u n 0 = 0)
    (hu' : ∀ n : ℤ, K < n.natAbs → ∀ x ∈ Ioo 0 T, HasDerivAt (u n) (du n x) x)
    (hdu : ∀ n : ℤ, K < n.natAbs → ∀ x ∈ Ioo 0 T,
      HasDerivAt (du n) (stripFreq n ^ 2 • u n x - stripAngularProduct c u n x) x)
    (hw : stripB T (s + 1) w)
    (he : ∀ n, EqOn (w n) (stripHighRHS T K (fun j => u j T)
      (stripAngularProduct c (fun j x => stripLower K u j x + w j x)) n) (Icc 0 T)) :
    stripB T (s + 1) u ∧ ∀ n, EqOn (stripUpper K u n) (w n) (Icc 0 T) := by
  obtain ⟨ha, sa, hb⟩ := stripB_majorant hT hs hc
  have hf := (stripAngularProduct_pointmass hc.1 ha sa hb hu).1.1
  have hsplit : (fun j x => stripLower K u j x + stripUpper K u j x) = u := by
    funext j x
    by_cases hn : K < j.natAbs <;> simp [stripLower, stripUpper, hn]
  have heu : ∀ n, EqOn (stripUpper K u n) (stripHighRHS T K (fun j => u j T)
      (stripAngularProduct c (fun j x => stripLower K u j x + stripUpper K u j x)) n)
      (Icc 0 T) := by
    rw [hsplit]
    exact fun n x hx => stripHighRHS_representation hT K hf hu.1 h0 hu' hdu n x hx
  obtain ⟨hhi, hlo⟩ := stripUniformSq.project K hu
  have hi := stripHighRHS_identify hT K hs (fun j => u j T) hc hhi (stripB_uniformSq hT hw)
    hlo hK heu he
  refine ⟨stripB_of_high K hu.1 hw ?_, hi⟩
  intro n hn x hx
  simpa only [stripUpper, if_pos hn] using hi n hx

/-- Multiplication by a constant times exp(-iθ) is a bounded map of
the full-width trace, with the correct shift n ↦ n+1. -/
theorem strip_shifted_trace {L : ℝ} (hL : 0 < L) {s : ℕ} {f : ℤ → ℝ → ℂ}
    (hf : stripB (2 * L) s f) (c : ℂ) :
    Summable (fun n => (stripBracket n ^ s *
      (Real.exp (stripFreq n * L) * ‖c * f (n + 1) L‖)) ^ 2) ∧
    Real.sqrt (∑' n, (stripBracket n ^ s *
      (Real.exp (stripFreq n * L) * ‖c * f (n + 1) L‖)) ^ 2) ≤
      2 ^ s * Real.exp L * ‖c‖ * stripBNorm (2 * L) s f := by
  let v := fun n => stripBracket n ^ s *
    (Real.exp (stripFreq n * L) * ‖c * f (n + 1) L‖)
  have hs : Summable (fun n => stripColumn (2 * L) s f (n + 1) ^ 2) :=
    (Equiv.addRight (1 : ℤ)).summable_iff.mpr hf.2
  have hi : ∀ n, 0 ≤ v n ∧ v n ≤
      2 ^ s * Real.exp L * ‖c‖ * stripColumn (2 * L) s f (n + 1) := by
    intro n
    have hp : stripBracket n ≤ 2 * stripBracket (n + 1) := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨mul_nonneg (by norm_num) (stripBracket_nonneg _), ?_⟩
      rw [stripFreq_eq, sq_abs, mul_pow, stripBracket_sq, Int.cast_add, Int.cast_one]
      nlinarith [sq_nonneg (3 * (n : ℝ) + 4)]
    have hq : stripFreq n ≤ stripFreq (n + 1) + 1 := by
      simpa [stripFreq_eq] using abs_add_le ((n : ℝ) + 1) (-1)
    have hr : Real.exp (stripFreq n * L) ≤ Real.exp L * Real.exp (stripFreq (n + 1) * L) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith [mul_le_mul_of_nonneg_right hq hL.le]
    have hn := pow_nonneg (stripBracket_nonneg n) s
    have hp' := pow_le_pow_left₀ (stripBracket_nonneg n) hp s
    rw [mul_pow] at hp'
    refine ⟨mul_nonneg hn (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)), ?_⟩
    unfold v
    rw [norm_mul]
    refine (mul_le_mul hp' (mul_le_mul_of_nonneg_right hr
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))) (by positivity) (hn.trans hp')).trans ?_
    have hmid := stripModeSup_mid hL (stripFreq (n + 1)) (hf.1 (n + 1))
    have hb := mul_le_mul_of_nonneg_left hmid (pow_nonneg (stripBracket_nonneg (n + 1)) s)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hb
      (show 0 ≤ 2 ^ s * Real.exp L * ‖c‖ by positivity))
    exact le_of_eq (by ring)
  have hh := strip_l2_bound (C := 2 ^ s * Real.exp L * ‖c‖) (by positivity) hs hi
  have hsum : (∑' n, stripColumn (2 * L) s f (n + 1) ^ 2) =
      ∑' n, stripColumn (2 * L) s f n ^ 2 :=
    (Equiv.addRight (1 : ℤ)).tsum_eq (fun n => stripColumn (2 * L) s f n ^ 2)
  rw [hsum] at hh
  exact hh

/-! ### Linearity and the low modes for the strip-space operator -/

theorem stripHighGreen_add {T : ℝ} (hT : 0 < T) (K : ℕ)
    {f g : ℤ → ℝ → ℂ} (hf : ∀ n, ContinuousOn (f n) (Icc 0 T))
    (hg : ∀ n, ContinuousOn (g n) (Icc 0 T)) (n : ℤ) (x : ℝ) :
    stripHighGreen T K (fun j y => f j y + g j y) n x =
      stripHighGreen T K f n x + stripHighGreen T K g n x := by
  by_cases hn : K < n.natAbs
  · have hk : Continuous (stripKernel T (stripFreq n) x) := by
      unfold stripKernel stripLift
      fun_prop
    simp only [stripHighGreen, if_pos hn, stripGreen, smul_add]
    exact intervalIntegral.integral_add
      ((hk.continuousOn.smul (hf n)).intervalIntegrable_of_Icc hT.le)
      ((hk.continuousOn.smul (hg n)).intervalIntegrable_of_Icc hT.le)
  · simp [stripHighGreen, hn]

theorem stripHighGreen_smul (T : ℝ) (K : ℕ) (z : ℂ) (f : ℤ → ℝ → ℂ)
    (n : ℤ) (x : ℝ) :
    stripHighGreen T K (fun j y => z * f j y) n x = z * stripHighGreen T K f n x := by
  by_cases hn : K < n.natAbs
  · simp only [stripHighGreen, if_pos hn, stripGreen]
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y _
    exact smul_comm _ z _
  · simp [stripHighGreen, hn]

theorem stripHighLift_add (T : ℝ) (K : ℕ) (u v : ℤ → ℂ) (n : ℤ) (x : ℝ) :
    stripHighLift T K (fun j => u j + v j) n x =
      stripHighLift T K u n x + stripHighLift T K v n x := by
  by_cases hn : K < n.natAbs <;> simp [stripHighLift, hn, smul_add]

theorem stripHighLift_smul (T : ℝ) (K : ℕ) (z : ℂ) (u : ℤ → ℂ) (n : ℤ) (x : ℝ) :
    stripHighLift T K (fun j => z * u j) n x = z * stripHighLift T K u n x := by
  by_cases hn : K < n.natAbs
  · simp only [stripHighLift, if_pos hn]
    exact smul_comm _ z _
  · simp [stripHighLift, hn]

theorem stripLower_mem {T : ℝ} (hT : 0 < T) (K s : ℕ) {u : ℤ → ℝ → ℂ}
    (hc : ∀ n, ContinuousOn (u n) (Icc 0 T)) : stripB T s (stripLower K u) := by
  have hz : stripB T s (fun _ _ => 0) := by
    refine ⟨fun _ => continuousOn_const, ?_⟩
    have hzero : ∀ m, stripModeSup T m (fun _ => 0) = 0 := by
      intro m
      exact le_antisymm (stripModeSup_le hT (by simp))
        (stripModeSup_nonneg hT m continuousOn_const)
    simp only [stripColumn, hzero, mul_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
    exact summable_zero
  refine stripB_of_high K ?_ hz ?_
  · intro n
    unfold stripLower
    by_cases hn : K < n.natAbs
    · simp only [if_pos hn]
      exact continuousOn_const
    · simpa only [if_neg hn] using hc n
  · intro n hn x _
    simp [stripLower, hn]

end FPW

end
