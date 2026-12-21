import FPW.Radiation

/-!
# The outgoing flux at large dilations

The hypothesis on the far trace concerns only unit directions. Continuity
is recovered on that circle by uniform approximation. We retain the full
factor r in the derivative in the position-vector direction.
-/

noncomputable section
namespace FPW.Flow

open Filter Set
open scoped Topology

variable {k : ℝ} {u F : Field}

theorem far_approx (hfar : FarExpansion k u F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : ℝ, 0 < T ∧ ∀ r ≥ T, ∀ e : ℂ, ‖e‖ = 1 → ‖farTrace k u r e - F e‖ < δ := by
  obtain ⟨C, A, _, hA, h⟩ := hfar
  refine ⟨max A (C / δ + 1), hA.trans_le (le_max_left _ _), ?_⟩
  intro r hr e he
  have ha : A ≤ r := (le_max_left _ _).trans hr
  have hc : C / δ < r := (lt_add_one _).trans_le ((le_max_right _ _).trans hr)
  exact (h r ha e he).trans_lt ((div_lt_iff₀ (hA.trans_le ha)).mpr ((div_lt_iff₀' hδ).mp hc))

theorem far_uniform (hfar : FarExpansion k u F) :
    TendstoUniformlyOn (farTrace k u) F atTop (Metric.sphere (0 : ℂ) 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨T, _, ht⟩ := far_approx hfar hε
  filter_upwards [eventually_ge_atTop T] with r hr e he
  rw [dist_comm, dist_eq_norm]
  exact ht r hr e (by simpa [Metric.mem_sphere] using he)

theorem far_continuous (hu : Continuous u) (hfar : FarExpansion k u F) :
    ContinuousOn F (Metric.sphere (0 : ℂ) 1) := by
  apply (far_uniform hfar).continuousOn
  refine (Eventually.of_forall fun r ↦ ?_).frequently
  exact (continuous_const.mul (hu.comp (continuous_const.mul continuous_id))).continuousOn

theorem far_bounded (hu : Continuous u) (hfar : FarExpansion k u F) :
    ∃ B : ℝ, 0 < B ∧ ∀ e : ℂ, ‖e‖ = 1 → ‖F e‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn
    (far_continuous hu hfar)
  exact ⟨max B 1, zero_lt_one.trans_le (le_max_right _ _), fun e he ↦
    (hB e (by simpa [Metric.mem_sphere] using he)).trans (le_max_left _ _)⟩

theorem norm_farTrace (k : ℝ) (u : Field) (r : ℝ) (e : ℂ) :
    ‖farTrace k u r e‖ = Real.sqrt r * ‖u ((r : ℂ) * e)‖ := by
  rw [farTrace, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp]
  simp [Complex.mul_re]

private theorem scalar_flux {r : ℝ} (hr : 0 ≤ r) (k : ℝ) (z w : ℂ) :
    |(star z * (r • w)).im - k * (Real.sqrt r * ‖z‖) ^ 2| ≤
      (Real.sqrt r * ‖z‖) * (Real.sqrt r * ‖w - Complex.I * k * z‖) := by
  let d := w - Complex.I * k * z
  have he : (star z * (r • w)).im - k * (Real.sqrt r * ‖z‖) ^ 2 =
      r * (star z * d).im := by
    rw [mul_pow, Real.sq_sqrt hr, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [d, Complex.star_def, Complex.real_smul, Complex.mul_im, Complex.mul_re,
      Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [he, abs_mul, abs_of_nonneg hr, mul_mul_mul_comm, ← sq, Real.sq_sqrt hr]
  have hb := Complex.abs_im_le_norm (star z * d)
  rw [norm_mul, norm_star] at hb
  exact mul_le_mul_of_nonneg_left hb hr

theorem outgoing_error {r : ℝ} (hr : 0 ≤ r) (k : ℝ) (u : Field) (e : ℂ) :
    |(star (u ((r : ℂ) * e)) * fderiv ℝ u ((r : ℂ) * e) ((r : ℂ) * e)).im -
        k * ‖farTrace k u r e‖ ^ 2| ≤
      ‖farTrace k u r e‖ * (Real.sqrt r * ‖radiativeDiff k u r e‖) := by
  have he : fderiv ℝ u ((r : ℂ) * e) ((r : ℂ) * e) =
      r • fderiv ℝ u ((r : ℂ) * e) e :=
    map_smul (fderiv ℝ u ((r : ℂ) * e)) r e
  rw [he, norm_farTrace]
  exact scalar_flux hr k _ _

private theorem flux_compare {k a b j B δ d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hB : 0 < B)
    (hd : 0 ≤ d) (hdδ : d < δ) (hbB : b ≤ B) (hab : |a - b| < min δ 1)
    (hj : |j - k * a ^ 2| ≤ a * d) :
    |j - k * b ^ 2| < ((B + 1) + |k| * (2*B + 1)) * δ := by
  have hδ : 0 < δ := hd.trans_lt hdδ
  have hab' := lt_min_iff.mp hab
  have haB : a ≤ B + 1 := by linarith [le_abs_self (a-b), hab'.2]
  apply (abs_sub_le j (k * a ^ 2) (k * b ^ 2)).trans_lt
  rw [add_mul (B + 1)]
  refine add_lt_add_of_lt_of_le (hj.trans_lt ?_) ?_
  · exact (mul_le_mul_of_nonneg_right haB hd).trans_lt
      (mul_lt_mul_of_pos_left hdδ (by positivity))
  · rw [← mul_sub, sq_sub_sq, abs_mul, abs_mul, abs_of_nonneg (add_nonneg ha hb), ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith : a+b ≤ 2*B+1) (abs_nonneg _))
      hab'.1.le (abs_nonneg _) (by positivity)

theorem flux_radial (hu : Continuous u) (hfar : FarExpansion k u F) (hout : Sommerfeld k u) :
    ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧ ∀ r ≥ T, ∀ e : ℂ, ‖e‖ = 1 →
      |(star (u ((r : ℂ)*e)) * fderiv ℝ u ((r : ℂ)*e) ((r : ℂ)*e)).im - k * ‖F e‖ ^ 2| < ε := by
  intro ε hε
  obtain ⟨B, hB, hF⟩ := far_bounded hu hfar
  let C := (B + 1) + |k| * (2*B + 1)
  have hC : 0 < C := by unfold C; positivity
  let δ := ε / C
  have hδ : 0 < δ := div_pos hε hC
  obtain ⟨A, hA, h₁⟩ := far_approx hfar (lt_min hδ zero_lt_one)
  obtain ⟨D, _, h₂⟩ := hout δ hδ
  refine ⟨max A D, hA.trans_le (le_max_left _ _), ?_⟩
  intro r hr e he
  have ha := (le_max_left _ _).trans hr
  have hd : Real.sqrt r * ‖radiativeDiff k u r e‖ < δ :=
    h₂ r ((le_max_right _ _).trans hr) e he
  have hab := (abs_norm_sub_norm_le _ _).trans_lt (h₁ r ha e he)
  have h := flux_compare (norm_nonneg _) (norm_nonneg _) hB (by positivity) hd
    (hF e he) hab (outgoing_error (hA.trans_le ha).le k u e)
  exact h.trans_eq (mul_div_cancel₀ ε hC.ne')

/-- A dilation samples only radii larger than R, with no upper cutoff needed. -/
theorem flux_exterior (hu : Continuous u) (hfar : FarExpansion k u F) (hout : Sommerfeld k u) :
    ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧ ∀ R ≥ T, ∀ x : ℂ, 1 ≤ ‖x‖ →
      |(star (u (R • x)) * fderiv ℝ u (R • x) (R • x)).im -
        k * ‖F (‖x‖⁻¹ • x)‖ ^ 2| < ε := by
  intro ε hε
  obtain ⟨T, hT, ht⟩ := flux_radial hu hfar hout ε hε
  refine ⟨T, hT, ?_⟩
  intro R hR x hx
  have hp := zero_lt_one.trans_le hx
  have hr : T ≤ R * ‖x‖ := hR.trans (le_mul_of_one_le_right (hT.le.trans hR) hx)
  have he : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖⁻¹), inv_mul_cancel₀ hp.ne']
  have heq : ((R * ‖x‖ : ℝ) : ℂ) * (‖x‖⁻¹ • x) = R • x := by
    rw [← Complex.real_smul, mul_smul, smul_inv_smul₀ hp.ne']
  have h := ht _ hr _ he
  rwa [heq] at h

theorem flux_infinity (hu : Continuous u) (hfar : FarExpansion k u F) (hout : Sommerfeld k u) :
    ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧ ∀ R ≥ T, ∀ x : ℂ, 1 ≤ ‖x‖ → ‖x‖ ≤ 2 →
      |(star (u (R • x)) * fderiv ℝ u (R • x) (R • x)).im -
        k * ‖F (‖x‖⁻¹ • x)‖ ^ 2| < ε := by
  intro ε hε
  obtain ⟨T, hT, ht⟩ := flux_exterior hu hfar hout ε hε
  exact ⟨T, hT, fun R hR x hx _ ↦ ht R hR x hx⟩

theorem flux_infinity_eventually (hu : Continuous u) (hfar : FarExpansion k u F)
    (hout : Sommerfeld k u) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ x : ℂ, 1 ≤ ‖x‖ → ‖x‖ ≤ 2 →
      |(star (u (R • x)) * fderiv ℝ u (R • x) (R • x)).im -
        k * ‖F (‖x‖⁻¹ • x)‖ ^ 2| ≤ ε := by
  intro ε hε
  obtain ⟨T, _, ht⟩ := flux_exterior hu hfar hout ε hε
  filter_upwards [eventually_ge_atTop T] with R hR x hx _
  exact (ht R hR x hx).le

end FPW.Flow
