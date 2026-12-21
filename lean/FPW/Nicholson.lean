import FPW.Prelude
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Strict order of the ratios in Nicholson's positive-kernel representation. -/
namespace FPW

open MeasureTheory Set Filter

section Covariance

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [NeZero μ]

private theorem integral_strict_of_ae {f g : α → ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) (hlt : ∀ᵐ x ∂μ, f x < g x) :
    (∫ x, f x ∂μ) < ∫ x, g x ∂μ := by
  have hle : f ≤ᵐ[μ] g := hlt.mono fun _ h => h.le
  refine (integral_mono_ae hf hg hle).lt_of_ne ?_
  intro he
  obtain ⟨x, h₁, h₂⟩ := (hlt.and ((integral_eq_iff_of_ae_le hf hg hle).mp he)).exists
  exact h₁.ne h₂

/-- A strict integral determinant inequality. Integrating first in one variable
and then in the other only requires the four stated integrability bounds. -/
theorem integral_cross_strict [LinearOrder α] [NoAtoms μ]
    {D : Set α} (hD : ∀ᵐ x ∂μ, x ∈ D)
    {a b c d : α → ℝ} (ha : Integrable a μ) (hb : Integrable b μ)
    (hc : Integrable c μ) (hd : Integrable d μ)
    (hs : ∀ x ∈ D, ∀ y ∈ D, x < y →
      a x * d y + d x * a y < b x * c y + c x * b y) :
    (∫ x, a x ∂μ) * (∫ x, d x ∂μ) < (∫ x, b x ∂μ) * (∫ x, c x ∂μ) := by
  have hinner : ∀ᵐ x ∂μ, a x * (∫ y, d y ∂μ) + d x * (∫ y, a y ∂μ) <
      b x * (∫ y, c y ∂μ) + c x * (∫ y, b y ∂μ) := by
    filter_upwards [hD] with x hx
    have hxy : ∀ᵐ y ∂μ, a x * d y + d x * a y < b x * c y + c x * b y := by
      filter_upwards [hD, μ.ae_ne x] with y hy hne
      rcases lt_or_gt_of_ne hne with h | h
      · simpa only [mul_comm, add_comm] using hs y hy x hx h
      · exact hs x hx y hy h
    have h := integral_strict_of_ae
      ((hd.const_mul (a x)).add (ha.const_mul (d x)))
      ((hc.const_mul (b x)).add (hb.const_mul (c x))) hxy
    simp only [Pi.add_apply, integral_add (hd.const_mul (a x)) (ha.const_mul (d x)),
      integral_add (hc.const_mul (b x)) (hb.const_mul (c x)), integral_const_mul] at h
    exact h
  have h := integral_strict_of_ae
    ((ha.mul_const (∫ x, d x ∂μ)).add (hd.mul_const (∫ x, a x ∂μ)))
    ((hb.mul_const (∫ x, c x ∂μ)).add (hc.mul_const (∫ x, b x ∂μ))) hinner
  simp only [Pi.add_apply, integral_add (ha.mul_const _) (hd.mul_const _),
    integral_add (hb.mul_const _) (hc.mul_const _), integral_mul_const] at h
  linarith

/-- Strict Chebyshev inequality for oppositely ordered ratios B/A and H/L.
The reference factors A and L only need to be positive on a full-measure set. -/
theorem integral_chebyshev_opposite [LinearOrder α] [NoAtoms μ]
    {D : Set α} (hD : ∀ᵐ x ∂μ, x ∈ D)
    {A B L H : α → ℝ}
    (hA : ∀ x ∈ D, 0 < A x) (hL : ∀ x ∈ D, 0 < L x)
    (hBA : StrictAntiOn (fun x => B x / A x) D)
    (hHL : StrictMonoOn (fun x => H x / L x) D)
    (hAL : Integrable (fun x => A x * L x) μ)
    (hBL : Integrable (fun x => B x * L x) μ)
    (hAH : Integrable (fun x => A x * H x) μ)
    (hBH : Integrable (fun x => B x * H x) μ) :
    (∫ x, A x * L x ∂μ) * (∫ x, B x * H x ∂μ) <
      (∫ x, B x * L x ∂μ) * (∫ x, A x * H x ∂μ) := by
  refine integral_cross_strict hD hAL hBL hAH hBH ?_
  intro x hx y hy hxy
  have hr := (div_lt_div_iff₀ (hA y hy) (hA x hx)).mp (hBA hx hy hxy)
  have hw := (div_lt_div_iff₀ (hL x hx) (hL y hy)).mp (hHL hx hy hxy)
  linarith only [mul_pos (sub_pos.mpr hr) (sub_pos.mpr hw)]

end Covariance

open Real

/-- The angular weight ratio increases even when the smaller order is zero. -/
theorem strictMonoOn_cosh_ratio {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    StrictMonoOn (fun t => cosh (b * t) / cosh (a * t)) (Ioi 0) := by
  have hd (x : ℝ) : HasDerivAt (fun t => cosh (b * t) / cosh (a * t))
      ((sinh (b * x) * (b * 1) * cosh (a * x) -
        cosh (b * x) * (sinh (a * x) * (a * 1))) / cosh (a * x) ^ 2) x :=
    ((hasDerivAt_id' x).const_mul b).cosh.div
      ((hasDerivAt_id' x).const_mul a).cosh (cosh_pos _).ne'
  apply strictMonoOn_of_deriv_pos (convex_Ioi _) (fun x _ => (hd x).continuousAt.continuousWithinAt)
  intro x hxi
  have hx : 0 < x := interior_subset hxi
  rw [(hd x).deriv]
  apply div_pos _ (sq_pos_of_pos (cosh_pos _))
  have h₁ := sinh_pos_iff.mpr (mul_pos (ha.trans_lt hab) hx)
  have h₂ := sinh_pos_iff.mpr (sub_pos.mpr (mul_lt_mul_of_pos_right hab hx))
  rw [sinh_sub] at h₂
  linarith only [mul_pos (sub_pos.mpr hab) (mul_pos h₁ (cosh_pos (a * x))),
    mul_nonneg ha h₂.le]

private theorem positive_ray_neZero :
    NeZero ((volume : Measure ℝ).restrict (Ioi 0)) := by
  constructor
  simp [Measure.restrict_eq_zero, Real.volume_Ioi]

/-- Classical K₀,K₁ integral formulas and the first-order system equivalent to
the modified Bessel equation for K₀. No quotient monotonicity is assumed. -/
structure MacdonaldData (K₀ K₁ : ℝ → ℝ) : Prop where
  integral₀ : ∀ x > 0, K₀ x = ∫ u in Ioi (0 : ℝ), exp (-x * cosh u)
  integral₁ : ∀ x > 0, K₁ x = ∫ u in Ioi (0 : ℝ), exp (-x * cosh u) * cosh u
  integrable₀ : ∀ x > 0, IntegrableOn (fun u => exp (-x * cosh u)) (Ioi (0 : ℝ))
  integrable₁ : ∀ x > 0, IntegrableOn (fun u => exp (-x * cosh u) * cosh u) (Ioi (0 : ℝ))
  deriv₀ : ∀ x > 0, HasDerivAt K₀ (-K₁ x) x
  deriv₁ : ∀ x > 0, HasDerivAt K₁ (-K₀ x - K₁ x / x) x

namespace MacdonaldData

variable {K₀ K₁ : ℝ → ℝ} (h : MacdonaldData K₀ K₁)
include h

theorem pos₀ {x : ℝ} (hx : 0 < x) : 0 < K₀ x := by
  letI := positive_ray_neZero
  rw [h.integral₀ x hx]
  exact integral_exp_pos (h.integrable₀ x hx)

theorem lt₁ {x : ℝ} (hx : 0 < x) : K₀ x < K₁ x := by
  letI := positive_ray_neZero
  rw [h.integral₀ x hx, h.integral₁ x hx]
  apply integral_strict_of_ae (h.integrable₀ x hx) (h.integrable₁ x hx)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact lt_mul_of_one_lt_right (exp_pos _) (one_lt_cosh.mpr (ne_of_gt hu))

/-- q(x) = -x K₀'(x)/K₀(x). Its derivative is x (K₁²-K₀²)/K₀². -/
theorem logSlope_strictMono :
    StrictMonoOn (fun t => t * K₁ t / K₀ t) (Ioi 0) := by
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt (fun t => t * K₁ t / K₀ t)
      (((-x * K₀ x) * K₀ x - x * K₁ x * (-K₁ x)) / K₀ x ^ 2) x := by
    have hn : HasDerivAt (fun t => t * K₁ t) (-x * K₀ x) x := by
      have he : 1 * K₁ x + x * (-K₀ x - K₁ x / x) = -x * K₀ x := by
        rw [mul_sub, mul_comm x (K₁ x / x), div_mul_cancel₀ _ hx.ne']
        ring
      rw [← he]
      exact (hasDerivAt_id' x).mul (h.deriv₁ x hx)
    exact hn.div (h.deriv₀ x hx) (h.pos₀ hx).ne'
  apply strictMonoOn_of_deriv_pos (convex_Ioi _) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
  intro x hxi
  have hx : 0 < x := interior_subset hxi
  rw [(hd x hx).deriv]
  apply div_pos _ (sq_pos_of_pos (h.pos₀ hx))
  have h₀ := h.pos₀ hx
  have h₁ := h.lt₁ hx
  linarith only [mul_pos hx (mul_pos (sub_pos.mpr h₁) (add_pos (h₀.trans h₁) h₀))]

theorem ratio_strictAnti {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    StrictAntiOn (fun t => K₀ (b * t) / K₀ (a * t)) (Ioi 0) := by
  have hb := ha.trans hab
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt (fun t => K₀ (b * t) / K₀ (a * t))
      (((-K₁ (b * x)) * (b * 1) * K₀ (a * x) -
        K₀ (b * x) * ((-K₁ (a * x)) * (a * 1))) / K₀ (a * x) ^ 2) x :=
    ((h.deriv₀ _ (mul_pos hb hx)).comp x ((hasDerivAt_id' x).const_mul b)).div
      ((h.deriv₀ _ (mul_pos ha hx)).comp x ((hasDerivAt_id' x).const_mul a))
      (h.pos₀ (mul_pos ha hx)).ne'
  apply strictAntiOn_of_deriv_neg (convex_Ioi _) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
  intro x hxi
  have hx : 0 < x := interior_subset hxi
  rw [(hd x hx).deriv]
  apply div_neg_of_neg_of_pos _ (sq_pos_of_pos (h.pos₀ (mul_pos ha hx)))
  have hm := h.logSlope_strictMono (mul_pos ha hx) (mul_pos hb hx)
    (mul_lt_mul_of_pos_right hab hx)
  have hm' := (div_lt_div_iff₀ (h.pos₀ (mul_pos ha hx)) (h.pos₀ (mul_pos hb hx))).mp hm
  apply lt_of_not_ge
  intro hn
  linarith only [hm', mul_nonneg hx.le hn]

end MacdonaldData

/-- The positive-kernel integrand in Nicholson's formula. -/
noncomputable def nicholsonIntegrand (K₀ : ℝ → ℝ) (r : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  K₀ (r * (2 * sinh t)) * cosh (2 * (n : ℝ) * t)

/-- Strict comparison of the two orders for any positive arguments a < b. -/
theorem nicholson_integral_cross {K₀ K₁ : ℝ → ℝ} (h : MacdonaldData K₀ K₁)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) {n m : ℕ} (hnm : n < m)
    (han : IntegrableOn (nicholsonIntegrand K₀ a n) (Ioi 0))
    (hbn : IntegrableOn (nicholsonIntegrand K₀ b n) (Ioi 0))
    (ham : IntegrableOn (nicholsonIntegrand K₀ a m) (Ioi 0))
    (hbm : IntegrableOn (nicholsonIntegrand K₀ b m) (Ioi 0)) :
    (∫ t in Ioi 0, nicholsonIntegrand K₀ a n t) *
        (∫ t in Ioi 0, nicholsonIntegrand K₀ b m t) <
      (∫ t in Ioi 0, nicholsonIntegrand K₀ b n t) *
        (∫ t in Ioi 0, nicholsonIntegrand K₀ a m t) := by
  letI := positive_ray_neZero
  have hp (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : 0 < 2 * sinh t :=
    mul_pos two_pos (sinh_pos_iff.mpr ht)
  refine integral_chebyshev_opposite (D := Ioi 0)
    (A := fun t => K₀ (a * (2 * sinh t))) (B := fun t => K₀ (b * (2 * sinh t)))
    (L := fun t => cosh (2 * (n : ℝ) * t)) (H := fun t => cosh (2 * (m : ℝ) * t))
    (ae_restrict_mem measurableSet_Ioi) (fun t ht => h.pos₀ (mul_pos ha (hp t ht)))
    (fun _ _ => cosh_pos _) ?_ ?_ han hbn ham hbm
  · intro x hx y hy hxy
    exact h.ratio_strictAnti ha hab (hp x hx) (hp y hy)
      (mul_lt_mul_of_pos_left (sinh_strictMono hxy) two_pos)
  · exact strictMonoOn_cosh_ratio (by positivity)
      (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hnm) two_pos)

/-- Nicholson's representation with the classical normalization for
the squared modulus of Hₙ = Jₙ + iYₙ. -/
def NicholsonFormula (K₀ : ℝ → ℝ) (H : ℕ → ℝ → ℂ) : Prop :=
  ∀ n : ℕ, ∀ r > 0, ‖H n r‖ ^ 2 =
    (8 / π ^ 2) * ∫ t in Ioi 0, nicholsonIntegrand K₀ r n t

/-- Nonvanishing and the formula already force integrability: Lean assigns
zero to the Bochner integral of a nonintegrable function. -/
theorem NicholsonFormula.integrable {K₀ : ℝ → ℝ} {H : ℕ → ℝ → ℂ}
    (h : NicholsonFormula K₀ H) {n : ℕ} {r : ℝ} (hr : 0 < r) (hne : H n r ≠ 0) :
    IntegrableOn (nicholsonIntegrand K₀ r n) (Ioi 0) := by
  by_contra hbad
  have he := h n r hr
  rw [integral_undef hbad, mul_zero] at he
  exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne) he

/-- Strict decrease of the actual complex modulus ratio, including order 0.
The only inputs about H are nonvanishing and its Nicholson identity. -/
theorem strictAnti_hankel_ratio {K₀ K₁ : ℝ → ℝ} {H : ℕ → ℝ → ℂ}
    (hk : MacdonaldData K₀ K₁) (hn : NicholsonFormula K₀ H)
    (hne : ∀ n : ℕ, ∀ r > 0, H n r ≠ 0)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    StrictAnti (fun n : ℕ => ‖H n b / H n a‖) := by
  intro n m hnm
  have hb := ha.trans hab
  have hcross := nicholson_integral_cross hk ha hab hnm
    (hn.integrable ha (hne n a ha)) (hn.integrable hb (hne n b hb))
    (hn.integrable ha (hne m a ha)) (hn.integrable hb (hne m b hb))
  have hc : 0 < (8 / π ^ 2) ^ 2 := by positivity
  have hprod : ‖H n a‖ ^ 2 * ‖H m b‖ ^ 2 < ‖H n b‖ ^ 2 * ‖H m a‖ ^ 2 := by
    rw [hn n a ha, hn m b hb, hn n b hb, hn m a ha]
    linarith only [mul_lt_mul_of_pos_left hcross hc]
  change ‖H m b / H m a‖ < ‖H n b / H n a‖
  rw [norm_div, norm_div, div_lt_div_iff₀ (norm_pos_iff.mpr (hne m a ha))
    (norm_pos_iff.mpr (hne n a ha))]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow, mul_pow]
  linarith only [hprod]


section Moments

open scoped Topology

/-- Real exponential moments. Orders 0 and 1 are exactly K₀ and K₁. -/
noncomputable def macdonaldDensity (n : ℕ) (x t : ℝ) : ℝ :=
  exp (-x * cosh t) * cosh t ^ n

noncomputable def macdonaldMoment (n : ℕ) (x : ℝ) : ℝ :=
  ∫ t in Ioi 0, macdonaldDensity n x t

private theorem density_nonneg (n : ℕ) (x t : ℝ) : 0 ≤ macdonaldDensity n x t :=
  (mul_pos (exp_pos _) (pow_pos (cosh_pos t) n)).le

private theorem density_continuous (n : ℕ) (x : ℝ) :
    Continuous (macdonaldDensity n x) := by
  unfold macdonaldDensity
  fun_prop

private theorem density_zero_bound {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    macdonaldDensity 0 x t ≤ exp (-x * t) := by
  simp only [macdonaldDensity, pow_zero, mul_one]
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    ((self_le_sinh_iff.mpr ht).trans (sinh_lt_cosh t).le) (neg_nonpos.mpr hx.le))

private theorem density_succ_bound (n : ℕ) {x : ℝ} (hx : 0 < x) (t : ℝ) :
    macdonaldDensity (n+1) x t ≤ (2 / x) * macdonaldDensity n (x/2) t := by
  have hc : cosh t ≤ 2 / x * exp (x/2 * cosh t) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hx]
    linarith only [add_one_le_exp (x/2 * cosh t)]
  unfold macdonaldDensity
  rw [pow_succ, ← mul_assoc]
  calc
    _ ≤ (exp (-x * cosh t) * cosh t ^ n) * (2 / x * exp (x/2 * cosh t)) :=
      mul_le_mul_of_nonneg_left hc (density_nonneg n x t)
    _ = 2 / x * ((exp (-x * cosh t) * exp (x/2 * cosh t)) * cosh t ^ n) := by ring
    _ = _ := by rw [← exp_add, show -x * cosh t + x / 2 * cosh t = -(x/2) * cosh t by ring]

theorem macdonaldDensity_integrable (n : ℕ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (macdonaldDensity n x) (Ioi 0) := by
  induction n generalizing x with
  | zero =>
    refine Integrable.mono' (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hx) 0)
      (density_continuous 0 x).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (density_nonneg 0 x t)]
    exact density_zero_bound hx (le_of_lt ht)
  | succ n ih =>
    refine Integrable.mono' (Integrable.const_mul (ih (half_pos hx)) (2 / x))
      (density_continuous (n+1) x).aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_of_nonneg (density_nonneg (n+1) x t)]
    exact density_succ_bound n hx t

private theorem density_deriv_param (n : ℕ) (x t : ℝ) :
    HasDerivAt (fun y => macdonaldDensity n y t) (-macdonaldDensity (n+1) x t) x := by
  unfold macdonaldDensity
  rw [show -(exp (-x * cosh t) * cosh t ^ (n+1)) =
    exp (-x * cosh t) * (-1 * cosh t) * cosh t ^ n by rw [pow_succ]; ring]
  exact ((hasDerivAt_id' x).neg.mul_const (cosh t)).exp.mul_const (cosh t ^ n)

/-- Differentiation in x is dominated by the next moment at x/2. -/
theorem macdonaldMoment_deriv (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (macdonaldMoment n) (-macdonaldMoment (n+1) x) x := by
  have hlim := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := macdonaldDensity n)
    (F' := fun y t => -macdonaldDensity (n+1) y t)
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (bound := macdonaldDensity (n+1) (x/2))
    (Ioi_mem_nhds (half_lt_self hx))
    (Eventually.of_forall fun y => (density_continuous n y).aestronglyMeasurable)
    (macdonaldDensity_integrable n hx)
    ((density_continuous (n+1) x).neg.aestronglyMeasurable)
    (by
      filter_upwards with t
      intro y hy
      rw [norm_neg, Real.norm_of_nonneg (density_nonneg _ _ _)]
      exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (le_of_lt hy)) (cosh_pos t).le))
        (pow_nonneg (cosh_pos t).le _))
    (macdonaldDensity_integrable (n+1) (half_pos hx))
    (Eventually.of_forall fun t y _ => density_deriv_param n y t)
  have hd := hlim.2
  rw [integral_neg] at hd
  exact hd

private theorem density_boundary_limit {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t => exp (-x * cosh t) * sinh t) atTop (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ => exp (-(x/2) * t)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop
      (neg_lt_zero.mpr (half_pos hx)) tendsto_id)
  have hub : Tendsto (fun t => (2/x) * exp (-(x/2) * t)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul (2 / x)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact mul_nonneg (exp_pos _).le (sinh_nonneg_iff.mpr ht)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    calc
      _ ≤ macdonaldDensity 1 x t := by
        rw [macdonaldDensity, pow_one]
        exact mul_le_mul_of_nonneg_left (sinh_lt_cosh t).le (exp_pos _).le
      _ ≤ (2/x) * macdonaldDensity 0 (x/2) t := density_succ_bound 0 hx t
      _ ≤ _ := mul_le_mul_of_nonneg_left (density_zero_bound (half_pos hx) ht)
        (div_pos two_pos hx).le

private theorem density_boundary_deriv (x t : ℝ) :
    HasDerivAt (fun s => exp (-x * cosh s) * sinh s)
      (macdonaldDensity 1 x t - x * (macdonaldDensity 2 x t - macdonaldDensity 0 x t)) t := by
  unfold macdonaldDensity
  rw [show exp (-x * cosh t) * cosh t ^ 1 -
        x * (exp (-x * cosh t) * cosh t ^ 2 - exp (-x * cosh t) * cosh t ^ 0) =
      exp (-x * cosh t) * (-x * sinh t) * sinh t + exp (-x * cosh t) * cosh t by
    rw [pow_one, pow_zero, cosh_sq]
    ring]
  exact ((hasDerivAt_cosh t).const_mul (-x)).exp.mul (hasDerivAt_sinh t)

/-- Integrate the derivative of exp(-x cosh t) sinh t. Both boundary terms vanish. -/
theorem macdonaldMoment_recurrence {x : ℝ} (hx : 0 < x) :
    macdonaldMoment 1 x / x = macdonaldMoment 2 x - macdonaldMoment 0 x := by
  have h₀ := macdonaldDensity_integrable 0 hx
  have h₁ := macdonaldDensity_integrable 1 hx
  have h₂ := macdonaldDensity_integrable 2 hx
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto'
    (a := 0) (f' := fun t => macdonaldDensity 1 x t -
      x * (macdonaldDensity 2 x t - macdonaldDensity 0 x t))
    (fun t _ => density_boundary_deriv x t)
    (Integrable.sub h₁ (Integrable.const_mul (Integrable.sub h₂ h₀) x))
    (density_boundary_limit hx)
  have h₂₀ : IntegrableOn (fun t => macdonaldDensity 2 x t - macdonaldDensity 0 x t)
      (Ioi 0) := Integrable.sub h₂ h₀
  rw [integral_sub h₁ (Integrable.const_mul h₂₀ x),
    integral_const_mul, integral_sub h₂ h₀, sinh_zero, mul_zero, sub_zero] at hh
  rw [div_eq_iff hx.ne']
  unfold macdonaldMoment
  linarith only [hh]

/-- Direct construction of both modified Bessel input functions. -/
theorem macdonaldMoment_data : MacdonaldData (macdonaldMoment 0) (macdonaldMoment 1) where
  integral₀ x _ := by simp only [macdonaldMoment, macdonaldDensity, pow_zero, mul_one]
  integral₁ x _ := by simp only [macdonaldMoment, macdonaldDensity, pow_one]
  integrable₀ x hx := by
    have hi := macdonaldDensity_integrable 0 hx
    unfold macdonaldDensity at hi
    simpa only [pow_zero, mul_one] using hi
  integrable₁ x hx := by
    have hi := macdonaldDensity_integrable 1 hx
    unfold macdonaldDensity at hi
    simpa only [pow_one] using hi
  deriv₀ x hx := macdonaldMoment_deriv 0 hx
  deriv₁ x hx := by
    rw [macdonaldMoment_recurrence hx, show -macdonaldMoment 0 x -
      (macdonaldMoment 2 x - macdonaldMoment 0 x) = -macdonaldMoment 2 x by ring]
    exact macdonaldMoment_deriv 1 hx

end Moments

section NicholsonBounds

private theorem one_add_sq_half_le_cosh {t : ℝ} (ht : 0 ≤ t) :
    1 + t ^ 2 / 2 ≤ cosh t := by
  have h₁ := pow_le_pow_left₀ (div_nonneg ht two_pos.le) (self_le_sinh_iff.mpr (div_nonneg ht two_pos.le)) 2
  have h₂ := cosh_two_mul (t/2)
  rw [show 2 * (t / 2) = t by ring, cosh_sq] at h₂
  linarith only [h₁, h₂]

private theorem sq_half_le_sinh {t : ℝ} (ht : 0 ≤ t) : t ^ 2 / 2 ≤ sinh t := by
  have h := exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  linarith only [h, cosh_sub_sinh t, one_add_sq_half_le_cosh ht]

/-- A Gaussian majorant handles the singularity at the origin without using
a small-argument asymptotic expansion of K₀. -/
private theorem macdonald_gaussian_bound {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    macdonaldMoment 0 (r * (2 * sinh t)) ≤
      exp (-2 * r * sinh t) * (√(π / (r*t)) / 2) := by
  have hs := sinh_pos_iff.mpr ht
  have hx := mul_pos hr (mul_pos two_pos hs)
  rw [macdonaldMoment_data.integral₀ _ hx, ← integral_gaussian_Ioi, ← integral_const_mul]
  refine integral_mono_ae (macdonaldMoment_data.integrable₀ _ hx)
    (Integrable.const_mul (integrable_exp_neg_mul_sq (mul_pos hr ht)).integrableOn _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [← exp_add]
  apply exp_le_exp.mpr
  linarith only [
    mul_le_mul_of_nonneg_left (one_add_sq_half_le_cosh (le_of_lt hu)) (mul_pos hr hs).le,
    mul_le_mul_of_nonneg_left (self_le_sinh_iff.mpr ht.le) (mul_nonneg hr.le (sq_nonneg u))]

private theorem angular_exp_bound {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (n : ℕ) :
    exp (-2 * r * sinh t) * cosh (2 * (n : ℝ) * t) ≤
      exp ((2 * (n : ℝ) + 1) ^ 2 / (4 * r)) * exp (-t) := by
  have he : cosh (2 * (n : ℝ) * t) ≤ exp (2 * (n : ℝ) * t) := by
    rw [← cosh_add_sinh]
    exact le_add_of_nonneg_right (sinh_nonneg_iff.mpr (by positivity))
  refine (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans ?_
  rw [← exp_add, ← exp_add]
  apply exp_le_exp.mpr
  have hquad : (2 * (n : ℝ) + 1) * t - r * t ^ 2 ≤
      (2 * (n : ℝ) + 1) ^ 2 / (4 * r) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [sq_nonneg (2 * r * t - (2 * (n : ℝ) + 1))]
  linarith only [hquad, mul_le_mul_of_nonneg_left (sq_half_le_sinh ht.le) hr.le]

theorem nicholson_integrand_pos {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (n : ℕ) :
    0 < nicholsonIntegrand (macdonaldMoment 0) r n t :=
  mul_pos (macdonaldMoment_data.pos₀ (mul_pos hr (mul_pos two_pos (sinh_pos_iff.mpr ht))))
    (cosh_pos _)

/-- The global bound is C(r,n) exp(-t) t^(-1/2) on the entire positive half-line. -/
theorem nicholson_integrand_bound {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (n : ℕ) :
    nicholsonIntegrand (macdonaldMoment 0) r n t ≤
      (exp ((2 * (n : ℝ) + 1) ^ 2 / (4 * r)) * (√(π/r) / 2)) *
        (exp (-t) * t ^ ((1:ℝ) / 2 - 1)) := by
  have hp : t ^ ((1:ℝ) / 2 - 1) = (√t)⁻¹ := by
    rw [show (1:ℝ) / 2 - 1 = -(1/2) by ring, Real.rpow_neg ht.le, Real.sqrt_eq_rpow]
  have he : √(π / (r*t)) = √(π/r) * (√t)⁻¹ := by
    rw [← div_div, Real.sqrt_div (div_pos pi_pos hr).le]
    exact div_eq_mul_inv _ _
  unfold nicholsonIntegrand
  refine (mul_le_mul_of_nonneg_right (macdonald_gaussian_bound hr ht) (cosh_pos _).le).trans ?_
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right (angular_exp_bound hr ht n) (by positivity)).trans ?_
  rw [he, hp]
  exact le_of_eq (by ring)

/-- No nonvanishing or Wronskian input is required for integrability. -/
theorem nicholson_integrable {r : ℝ} (hr : 0 < r) (n : ℕ) :
    IntegrableOn (nicholsonIntegrand (macdonaldMoment 0) r n) (Ioi 0) := by
  have hmeas : ContinuousOn (nicholsonIntegrand (macdonaldMoment 0) r n) (Ioi 0) := by
    intro t ht
    have hd := macdonaldMoment_data.deriv₀ _ (mul_pos hr (mul_pos two_pos (sinh_pos_iff.mpr ht)))
    have hc : ContinuousAt (fun u => macdonaldMoment 0 (r * (2 * sinh u))) t :=
      hd.continuousAt.comp (f := fun u => r * (2 * sinh u)) (by fun_prop)
    exact (hc.mul (show ContinuousAt (fun u => cosh (2 * (n : ℝ) * u)) t by
      fun_prop)).continuousWithinAt
  refine Integrable.mono' (Integrable.const_mul (Real.GammaIntegral_convergent one_half_pos)
    (exp ((2 * (n : ℝ) + 1) ^ 2 / (4 * r)) * (√(π/r) / 2)))
    (hmeas.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (nicholson_integrand_pos hr ht n).le]
  exact nicholson_integrand_bound hr ht n

theorem nicholson_integral_pos {r : ℝ} (hr : 0 < r) (n : ℕ) :
    0 < ∫ t in Ioi 0, nicholsonIntegrand (macdonaldMoment 0) r n t := by
  letI := positive_ray_neZero
  have hz : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Ioi 0) := by simp
  have he := integral_strict_of_ae hz (nicholson_integrable hr n)
    ((ae_restrict_mem measurableSet_Ioi).mono (fun _ ht => nicholson_integrand_pos hr ht n))
  simpa only [integral_zero] using he

theorem strictAnti_nicholson_integral_ratio {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    StrictAnti (fun n : ℕ =>
      (∫ t in Ioi 0, nicholsonIntegrand (macdonaldMoment 0) b n t) /
      (∫ t in Ioi 0, nicholsonIntegrand (macdonaldMoment 0) a n t)) := by
  intro n m hnm
  have hb := ha.trans hab
  have hc := nicholson_integral_cross macdonaldMoment_data ha hab hnm
    (nicholson_integrable ha n) (nicholson_integrable hb n)
    (nicholson_integrable ha m) (nicholson_integrable hb m)
  apply (div_lt_div_iff₀ (nicholson_integral_pos ha m) (nicholson_integral_pos ha n)).mpr
  linarith only [hc]

/-- At fixed order, the Nicholson integral strictly decreases with radius. -/
theorem strictAntiOn_nicholson_integral (n : ℕ) :
    StrictAntiOn (fun r => ∫ t in Ioi 0, nicholsonIntegrand (macdonaldMoment 0) r n t)
      (Ioi 0) := by
  letI := positive_ray_neZero
  have hk : StrictAntiOn (macdonaldMoment 0) (Ioi 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi _)
      (fun x hx => (macdonaldMoment_data.deriv₀ x hx).continuousAt.continuousWithinAt)
    intro x hxi
    have hx : 0 < x := interior_subset hxi
    rw [(macdonaldMoment_data.deriv₀ x hx).deriv]
    exact neg_lt_zero.mpr ((macdonaldMoment_data.pos₀ hx).trans (macdonaldMoment_data.lt₁ hx))
  intro a ha b hb hab
  apply integral_strict_of_ae (nicholson_integrable hb n) (nicholson_integrable ha n)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' := mul_pos two_pos (sinh_pos_iff.mpr ht)
  exact mul_lt_mul_of_pos_right (hk (mul_pos ha ht') (mul_pos hb ht')
    (mul_lt_mul_of_pos_right hab ht')) (cosh_pos _)

end NicholsonBounds

namespace NicholsonFormula

variable {H : ℕ → ℝ → ℂ} (hn : NicholsonFormula (macdonaldMoment 0) H)
include hn

theorem ne_zero (n : ℕ) {r : ℝ} (hr : 0 < r) : H n r ≠ 0 := by
  have hp : 0 < ‖H n r‖ ^ 2 := by
    rw [hn n r hr]
    exact mul_pos (by positivity) (nicholson_integral_pos hr n)
  intro hz
  simp [hz] at hp

/-- At each integer order the radial modulus ratio is less than one. -/
theorem norm_ratio_lt_one {a b : ℝ} (ha : 0 < a) (hab : a < b) (n : ℕ) :
    ‖H n b / H n a‖ < 1 := by
  have hb := ha.trans hab
  rw [norm_div, div_lt_one (norm_pos_iff.mpr (hn.ne_zero n ha))]
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  rw [hn n b hb, hn n a ha]
  exact mul_lt_mul_of_pos_left (strictAntiOn_nicholson_integral n ha hb hab) (by positivity)

/-- Strict order comparison from the Nicholson identity alone. -/
theorem strictAnti {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    StrictAnti (fun n : ℕ => ‖H n b / H n a‖) :=
  strictAnti_hankel_ratio macdonaldMoment_data hn (fun n _ hr => hn.ne_zero n hr) ha hab

/-- Separation of the two entries in the shape derivative, including n = 1. -/
theorem pair_ne {a b : ℝ} (ha : 0 < a) (hab : a < b) (n : ℕ) :
    H (n+1) b / H (n+1) a ≠ star (H (n-1) b / H (n-1) a) := by
  have hlt : ‖H (n+1) b / H (n+1) a‖ < ‖H (n-1) b / H (n-1) a‖ :=
    hn.strictAnti ha hab ((Nat.sub_le n 1).trans_lt (Nat.lt_succ_self n))
  intro he
  rw [he, norm_star] at hlt
  exact lt_irrefl _ hlt

end NicholsonFormula

end FPW
