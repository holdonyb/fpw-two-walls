import FPW.HankelWronskian

/-!
# The logarithmic term and its error at zero

The Wronskian with the regular solution controls the derivative after
subtracting the logarithm. A bounded first estimate gives a finite limit.
Feeding this back into the Wronskian gains the sharp extra power of r.
-/

open Filter Complex
open scoped Real Topology

noncomputable section
namespace FPW.Hankel

def part (r : ℝ) : ℂ := raw r - beta * (Real.log r : ℂ)
def partD (r : ℝ) : ℂ := rawD r - beta / r

theorem part_hasDerivAt {r : ℝ} (hr : 0 < r) : HasDerivAt part (partD r) r := by
  unfold part partD
  convert! (raw_hasDerivAt hr).sub
    ((Real.hasDerivAt_log hr.ne').ofReal_comp.const_mul beta) using 1
  rw [Complex.ofReal_inv, div_eq_mul_inv]

theorem partD_estimate {r : ℝ} (hr : 0 < r) :
    ‖partD r‖ ≤ r ^ 2 * ‖rawD r‖ + r * ‖raw r‖ := by
  have he : partD r = (1 - (besselJ0 r : ℂ)) * rawD r - (besselJ1 r : ℂ) * raw r := by
    rw [partD, ← regularWr_eq hr, regularWr, flux]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
    ring
  rw [he]
  apply (norm_sub_le _ _).trans
  rw [norm_mul, norm_mul, norm_sub_rev, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (abs_besselJ0_sub_one_le r) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right ((abs_besselJ1_le r).trans_eq (abs_of_pos hr)) (norm_nonneg _))

theorem partD_coarse {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ‖partD r‖ ≤ 3 * Real.sqrt π := by
  have hs := Real.sqrt_pos.mpr hr
  have hp := Real.sqrt_pos.mpr Real.pi_pos
  have hs1 : Real.sqrt r ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hr1
  have hmul : r * (Real.sqrt π / Real.sqrt r) = Real.sqrt r * Real.sqrt π := by
    rw [← mul_div_assoc, div_eq_iff hs.ne']
    calc
      r * Real.sqrt π = (Real.sqrt r) ^ 2 * Real.sqrt π := by rw [Real.sq_sqrt hr.le]
      _ = _ := by ring
  apply (partD_estimate hr).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left (rawD_norm hr) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (raw_norm hr) hr.le)).trans
  calc
    _ = r * (Real.sqrt π / Real.sqrt r) * (r + 3 / 2) := by
      field_simp
      ring
    _ ≤ Real.sqrt π * 3 := by
      rw [hmul]
      exact mul_le_mul (mul_le_of_le_one_left hp.le hs1) (by linarith only [hr1])
        (by positivity) hp.le
    _ = _ := mul_comm _ _

private theorem part_mvt {r C : ℝ}
    (hd : ∀ t, 0 < t → t ≤ r → ‖partD t‖ ≤ C)
    {x y : ℝ} (hx : 0 < x) (hxr : x ≤ r) (hy : 0 < y) (hyr : y ≤ r) :
    ‖part x - part y‖ ≤ C * |x - y| := by
  rw [← Real.norm_eq_abs]
  refine (convex_Ioc (𝕜 := ℝ) 0 r).norm_image_sub_le_of_norm_deriv_le
    (fun t ht ↦ (part_hasDerivAt ht.1).differentiableAt) ?_ ⟨hy, hyr⟩ ⟨hx, hxr⟩
  intro t ht
  rw [(part_hasDerivAt ht.1).deriv]
  exact hd t ht.1 ht.2

theorem part_limit_exists : ∃ b : ℂ, Tendsto part (𝓝[>] (0 : ℝ)) (𝓝 b) := by
  rw [← cauchy_map_iff_exists_tendsto, Metric.cauchy_iff]
  refine ⟨inferInstance, ?_⟩
  intro ε hε
  have hk : 0 < 3 * Real.sqrt π := by positivity
  let d := min 1 (ε / (3 * Real.sqrt π))
  have hd : 0 < d := lt_min zero_lt_one (div_pos hε hk)
  refine ⟨part '' Set.Ioo 0 d, ?_, ?_⟩
  · rw [Filter.mem_map]
    exact mem_of_superset (Ioo_mem_nhdsGT hd)
      (show Set.Ioo 0 d ⊆ part ⁻¹' (part '' Set.Ioo 0 d) from Set.subset_preimage_image _ _)
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hx1 := (lt_min_iff.mp hx.2).1.le
    have hy1 := (lt_min_iff.mp hy.2).1.le
    rw [dist_eq_norm]
    apply (part_mvt (fun _ hu hu1 ↦ partD_coarse hu hu1) hx.1 hx1 hy.1 hy1).trans_lt
    apply (lt_div_iff₀' hk).mp
    refine lt_of_lt_of_le ?_ (min_le_right 1 _)
    exact abs_sub_lt_iff.mpr ⟨by linarith only [hx.2, hy.1], by linarith only [hy.2, hx.1]⟩

def constant : ℂ := part_limit_exists.choose

theorem part_limit : Tendsto part (𝓝[>] (0 : ℝ)) (𝓝 constant) :=
  part_limit_exists.choose_spec

theorem part_norm {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ‖part r‖ ≤ 4 * Real.sqrt π := by
  have h := part_mvt (fun _ hu hu1 ↦ partD_coarse hu hu1) hr hr1 zero_lt_one le_rfl
  have h0 : ‖part 1‖ ≤ Real.sqrt π := by
    simpa [part] using raw_norm (r := 1) zero_lt_one
  have h1 : |r - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h2 := h.trans (mul_le_of_le_one_right (by positivity) h1)
  linarith only [h0, h2, norm_le_norm_sub_add (part r) (part 1)]

def logBound : ℝ := 7 * Real.sqrt π + ‖beta‖

theorem logBound_pos : 0 < logBound := by unfold logBound; positivity

theorem raw_near_bound {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ‖raw r‖ ≤ 4 * Real.sqrt π + ‖beta‖ * |Real.log r| := by
  have h := norm_le_norm_sub_add (raw r) (beta * (Real.log r : ℂ))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h
  exact h.trans (add_le_add (part_norm hr hr1) le_rfl)

theorem partD_sharp {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ‖partD r‖ ≤ logBound * (r * (1 + |Real.log r|)) := by
  have hD : ‖rawD r‖ ≤ 3 * Real.sqrt π + ‖beta‖ / r := by
    have h := norm_le_norm_sub_add (rawD r) (beta / (r : ℂ))
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le] at h
    exact h.trans (add_le_add (partD_coarse hr hr1) le_rfl)
  apply (partD_estimate hr).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left hD (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (raw_near_bound hr hr1) hr.le)).trans
  have h2 : r ^ 2 * (‖beta‖ / r) = r * ‖beta‖ := by field_simp
  have h3 := mul_le_mul_of_nonneg_right (pow_le_of_le_one hr.le hr1 (by decide : 2 ≠ 0))
    (show 0 ≤ 3 * Real.sqrt π by positivity)
  have h4 : 0 ≤ Real.sqrt π * (r * |Real.log r|) := by positivity
  unfold logBound
  linarith only [h2, h3, h4]

private theorem log_mono {x r : ℝ} (hx : 0 < x) (hxr : x ≤ r) (hr1 : r ≤ 1) :
    x * (1 + |Real.log x|) ≤ r * (1 + |Real.log r|) := by
  have hr := lt_of_lt_of_le hx hxr
  rw [abs_of_nonpos (Real.log_nonpos hx.le (hxr.trans hr1)),
    abs_of_nonpos (Real.log_nonpos hr.le hr1)]
  have h := Real.log_le_sub_one_of_pos (div_pos hr hx)
  rw [Real.log_div hr.ne' hx.ne'] at h
  have h1 := mul_le_mul_of_nonneg_left h hx.le
  have h2 := mul_le_mul_of_nonpos_right hxr (Real.log_nonpos hr.le hr1)
  have he : x * (r / x) = r := by field_simp
  linarith only [h1, h2, he]

theorem part_sharp {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ‖part r - constant‖ ≤ logBound * (r ^ 2 * (1 + |Real.log r|)) := by
  have hd (t : ℝ) (ht : 0 < t) (htr : t ≤ r) :
      ‖partD t‖ ≤ logBound * (r * (1 + |Real.log r|)) :=
    (partD_sharp ht (htr.trans hr1)).trans
      (mul_le_mul_of_nonneg_left (log_mono ht htr hr1) logBound_pos.le)
  apply le_of_tendsto ((tendsto_const_nhds (x := part r)).sub part_limit).norm
  filter_upwards [Ioc_mem_nhdsGT hr] with x hx
  apply (part_mvt hd hr le_rfl hx.1 hx.2).trans
  have ha : |r - x| ≤ r := by
    rw [abs_of_nonneg (sub_nonneg.mpr hx.2)]
    exact sub_le_self _ hx.1.le
  apply (mul_le_mul_of_nonneg_left ha
    (mul_nonneg logBound_pos.le (show 0 ≤ r * (1 + |Real.log r|) by positivity))).trans
  exact le_of_eq (by ring)

end FPW.Hankel
