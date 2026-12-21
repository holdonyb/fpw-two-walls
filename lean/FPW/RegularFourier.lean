import FPW.RegularPolar
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Regular Fourier coefficients are multiples of the regular radial mode

A scaled Wronskian has zero derivative. Its continuous value at the origin
is zero, solely from the field and its first derivative there. An adjacent
pair of Bessel functions never vanishes simultaneously, so a single complex
quotient determines the amplitude across all intermediate zeros.
-/

noncomputable section

namespace FPW.RegularFourier

open Filter Topology Set Metric

def J (m : ℕ) (r : ℝ) : ℂ := (besselJ m r : ℂ)

theorem J_continuous (m : ℕ) : Continuous (J m) :=
  Complex.continuous_ofReal.comp (continuous_besselJ m)

theorem J_hasDerivAt (m : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (J m) ((m : ℂ) / (r : ℂ) * J m r - J (m + 1) r) r := by
  refine (hasDerivAt_besselJ m hr.ne').ofReal_comp.congr_deriv ?_
  unfold J
  push_cast
  rfl

theorem J_succ_hasDerivAt (m : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (J (m + 1)) (J m r - ((m : ℂ) + 1) / (r : ℂ) * J (m + 1) r) r := by
  refine (hasDerivAt_besselJ_succ m hr.ne').ofReal_comp.congr_deriv ?_
  unfold J
  push_cast
  rfl

theorem J_pair_nonzero (m : ℕ) {r : ℝ} (hr : 0 < r) :
    J m r + Complex.I * J (m + 1) r ≠ 0 := by
  have hnot (k : ℕ) : besselJ k r = 0 → besselJ (k + 1) r = 0 → False := by
    induction k with
    | zero =>
      rw [besselJ_zero_eq, Nat.zero_add, besselJ_one_eq]
      exact fun h₀ h₁ => besselJ0_ne_of_besselJ1_zero hr h₁ h₀
    | succ k ih =>
      intro h₁ h₂
      change besselJ (k + 2) r = 0 at h₂
      rw [besselJ_rec k hr.ne', h₁, mul_zero, zero_sub, neg_eq_zero] at h₂
      exact ih h₂ h₁
  intro h
  have h₁ := congrArg Complex.re h
  have h₂ := congrArg Complex.im h
  simp [J, Complex.mul_re, Complex.mul_im] at h₁ h₂
  exact hnot m h₁ h₂

def wr (v : ℂ → ℂ) (n : ℤ) (r : ℝ) : ℂ :=
  (r : ℂ) * (coeffD v n r * J n.natAbs r + coeff v n r * J (n.natAbs + 1) r) -
    (n.natAbs : ℂ) * (coeff v n r * J n.natAbs r)

def partner (v : ℂ → ℂ) (n : ℤ) (r : ℝ) : ℂ :=
  (n.natAbs : ℂ) / (r : ℂ) * coeff v n r - coeffD v n r

def amplitude (v : ℂ → ℂ) (n : ℤ) (r : ℝ) : ℂ :=
  (coeff v n r + Complex.I * partner v n r) /
    (J n.natAbs r + Complex.I * J (n.natAbs + 1) r)

variable {v : ℂ → ℂ} {R r : ℝ}

private theorem coeff_ode_abs (hv : Helmholtz 1 v (ball 0 R)) (n : ℤ) (hr : r ∈ Ioo 0 R) :
    (r : ℂ) ^ 2 * coeffDD v n r + (r : ℂ) * coeffD v n r +
      ((r : ℂ) ^ 2 - (n.natAbs : ℂ) ^ 2) * coeff v n r = 0 := by
  have hh : (n.natAbs : ℂ) ^ 2 = (n : ℂ) ^ 2 := by
    cases n with
    | ofNat m => simp
    | negSucc m => rw [Int.cast_negSucc, neg_sq]; rfl
  rw [hh]
  exact coeff_ode hv n (by rw [abs_of_pos hr.1]; exact hr.2)

private theorem wr_algebra {z : ℂ} (hz : z ≠ 0) (a f d dd j k : ℂ)
    (he : z ^ 2 * dd + z * d + (z ^ 2 - a ^ 2) * f = 0) :
    (d * j + f * k) +
      z * (dd * j + d * (a / z * j - k) + (d * k + f * (j - (a + 1) / z * k))) -
      a * (d * j + f * (a / z * j - k)) = 0 := by
  linear_combination (norm := (field_simp; ring)) (j / z) * he

theorem wr_hasDerivAt (hv : Helmholtz 1 v (ball 0 R)) (n : ℤ) (hr : r ∈ Ioo 0 R) :
    HasDerivAt (wr v n) 0 r := by
  have h : |r| < R := by rw [abs_of_pos hr.1]; exact hr.2
  have hf := coeff_hasDerivAt hv n h
  have hd := coeffD_hasDerivAt hv n h
  have hj := J_hasDerivAt n.natAbs hr.1
  have hk := J_succ_hasDerivAt n.natAbs hr.1
  refine ((((hasDerivAt_id' r).ofReal_comp).mul ((hd.mul hj).add (hf.mul hk))).sub
    ((hf.mul hj).const_mul (n.natAbs : ℂ))).congr_deriv ?_
  simp only [Complex.ofReal_one, one_mul, Pi.add_apply, Pi.mul_apply]
  exact wr_algebra (Complex.ofReal_ne_zero.mpr hr.1.ne') _ _ _ _ _ _ (coeff_ode_abs hv n hr)

theorem wr_zero (hv : Helmholtz 1 v (ball 0 R)) (n : ℤ) (hr : r ∈ Ioo 0 R) :
    wr v n r = 0 := by
  have hR := hr.1.trans hr.2
  have h : |(0 : ℝ)| < R := by rwa [abs_zero]
  have hf := (coeff_hasDerivAt hv n h).continuousAt
  have hd := (coeffD_hasDerivAt hv n h).continuousAt
  have hj := (J_continuous n.natAbs).continuousAt (x := 0)
  have hk := (J_continuous (n.natAbs + 1)).continuousAt (x := 0)
  have hc : ContinuousAt (wr v n) 0 :=
    (Complex.continuous_ofReal.continuousAt.mul
      ((hd.mul hj).add (hf.mul hk))).sub (continuousAt_const.mul (hf.mul hj))
  have h₀ : wr v n 0 = 0 := by
    by_cases hm : n.natAbs = 0
    · simp [wr, hm]
    · simp [wr, J, besselJ, besselLeading, zero_pow hm]
  have he : (fun _ : ℝ => wr v n r) =ᶠ[𝓝[>] 0] wr v n := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hR)] with x hx hxr
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun _ hs => (wr_hasDerivAt hv n hs).differentiableAt.differentiableWithinAt)
      (fun _ hs => (wr_hasDerivAt hv n hs).deriv) hr ⟨hx, hxr⟩
  exact (tendsto_nhds_unique (tendsto_const_nhds.congr' he) hc.continuousWithinAt).trans h₀

theorem partner_identity (hv : Helmholtz 1 v (ball 0 R)) (n : ℤ) (hr : r ∈ Ioo 0 R) :
    coeff v n r * J (n.natAbs + 1) r - partner v n r * J n.natAbs r = 0 := by
  have he := wr_zero hv n hr
  have hz : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
  unfold wr at he
  unfold partner
  linear_combination (norm := (field_simp; ring)) (1 / (r : ℂ)) * he

theorem partner_hasDerivAt (hv : Helmholtz 1 v (ball 0 R)) (n : ℤ) (hr : r ∈ Ioo 0 R) :
    HasDerivAt (partner v n)
      (coeff v n r - ((n.natAbs : ℂ) + 1) / (r : ℂ) * partner v n r) r := by
  have h : |r| < R := by rw [abs_of_pos hr.1]; exact hr.2
  have hz : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
  refine ((((hasDerivAt_const r (n.natAbs : ℂ)).fun_div (hasDerivAt_id' r).ofReal_comp hz).mul
    (coeff_hasDerivAt hv n h)).sub (coeffD_hasDerivAt hv n h)).congr_deriv ?_
  rw [Complex.ofReal_one]
  unfold partner
  linear_combination (norm := (field_simp; ring)) (-(1 / (r : ℂ) ^ 2)) * coeff_ode_abs hv n hr

private theorem amplitude_algebra (a b f g j k : ℂ) (he : f * k - g * j = 0) :
    ((a * f - g + Complex.I * (f - b * g)) * (j + Complex.I * k) -
      (f + Complex.I * g) * (a * j - k + Complex.I * (j - b * k))) /
        (j + Complex.I * k) ^ 2 = 0 := by
  apply (div_eq_zero_iff).mpr
  left
  linear_combination (Complex.I * (a + Complex.I) + 1 + Complex.I * b) * he

theorem amplitude_hasDerivAt (hv : Helmholtz 1 v (ball 0 R)) (n : ℤ) (hr : r ∈ Ioo 0 R) :
    HasDerivAt (amplitude v n) 0 r := by
  have h : |r| < R := by rw [abs_of_pos hr.1]; exact hr.2
  have he : coeffD v n r =
      (n.natAbs : ℂ) / (r : ℂ) * coeff v n r - partner v n r := by unfold partner; ring
  have hf := coeff_hasDerivAt hv n h
  have hg := partner_hasDerivAt hv n hr
  have hj := J_hasDerivAt n.natAbs hr.1
  have hk := J_succ_hasDerivAt n.natAbs hr.1
  refine ((hf.add (hg.const_mul Complex.I)).div (hj.add (hk.const_mul Complex.I))
    (J_pair_nonzero n.natAbs hr.1)).congr_deriv ?_
  rw [he]
  simp only [Pi.add_apply]
  exact amplitude_algebra _ _ _ _ _ _ (partner_identity hv n hr)

theorem amplitude_mul (hv : Helmholtz 1 v (ball 0 R)) (n : ℤ) (hr : r ∈ Ioo 0 R) :
    coeff v n r = amplitude v n r * J n.natAbs r := by
  rw [amplitude, div_mul_eq_mul_div, eq_div_iff (J_pair_nonzero n.natAbs hr.1)]
  linear_combination Complex.I * (partner_identity hv n hr)

def scalar (v : ℂ → ℂ) (R : ℝ) (n : ℤ) : ℂ := amplitude v n (R / 2)

theorem coeff_eq_besselJ (hv : Helmholtz 1 v (ball 0 R)) (n : ℤ) (hr : r ∈ Ioo 0 R) :
    coeff v n r = scalar v R n * (besselJ n.natAbs r : ℂ) := by
  have hR := hr.1.trans hr.2
  have hm : R / 2 ∈ Ioo 0 R := ⟨by positivity, by linarith⟩
  have hc : amplitude v n r = scalar v R n :=
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun _ hs => (amplitude_hasDerivAt hv n hs).differentiableAt.differentiableWithinAt)
      (fun _ hs => (amplitude_hasDerivAt hv n hs).deriv) hr hm
  exact (amplitude_mul hv n hr).trans (congrArg (fun c => c * J n.natAbs r) hc)

theorem exists_coeff_besselJ (hv : Helmholtz 1 v (ball 0 R)) (_hR : 0 < R) (n : ℤ) :
    ∃ c : ℂ, ∀ r ∈ Ioo 0 R, coeff v n r = c * (besselJ n.natAbs r : ℂ) :=
  ⟨scalar v R n, fun _ hr => coeff_eq_besselJ hv n hr⟩

theorem coeff_eq_besselJ_nonneg (hv : Helmholtz 1 v (ball 0 R)) (n : ℤ)
    (hr : r ∈ Ico 0 R) : coeff v n r = scalar v R n * (besselJ n.natAbs r : ℂ) := by
  rcases hr.1.eq_or_lt with h | h
  · subst r
    have hR := hr.2
    have hc := (coeff_hasDerivAt hv n (r := 0) (by rwa [abs_zero])).continuousAt
    have he : coeff v n =ᶠ[𝓝[>] 0] fun s => scalar v R n * J n.natAbs s := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hR)] with x hx hxr
      exact coeff_eq_besselJ hv n ⟨hx, hxr⟩
    exact tendsto_nhds_unique hc.continuousWithinAt
      (((J_continuous n.natAbs).continuousAt.const_mul (scalar v R n)).continuousWithinAt.congr' he.symm)
  · exact coeff_eq_besselJ hv n ⟨h, hr.2⟩

end FPW.RegularFourier
