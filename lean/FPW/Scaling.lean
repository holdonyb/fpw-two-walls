import FPW.Contract

noncomputable section

namespace FPW

/-- Convert a physical point to the unit-wavenumber, unit-direction coordinates. -/
def coord (k : ℝ) (d x : ℂ) : ℂ :=
  (k : ℂ) * (star d * x)

variable {k : ℝ} {d : ℂ}

def coordCLE (hk : 0 < k) (hd : ‖d‖ = 1) : ℂ ≃L[ℝ] ℂ where
  toFun := coord k d
  invFun := fun x => (star d)⁻¹ * ((k : ℂ)⁻¹ * x)
  left_inv := by
    have h₁ : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
    have h₂ : (starRingEnd ℂ) d ≠ 0 := norm_ne_zero_iff.mp (by simp [hd])
    intro x
    simp [coord, h₁, h₂]
  right_inv := by
    have h₁ : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
    have h₂ : (starRingEnd ℂ) d ≠ 0 := norm_ne_zero_iff.mp (by simp [hd])
    intro x
    simp [coord, h₁, h₂]
  map_add' := by intros; simp [coord, mul_add]
  map_smul' := by
    intro r x
    simp [coord, Complex.real_smul]
    ring
  continuous_toFun := by unfold coord; fun_prop
  continuous_invFun := by fun_prop

@[simp] theorem coordCLE_apply (hk : 0 < k) (hd : ‖d‖ = 1) (x : ℂ) :
    coordCLE hk hd x = coord k d x := rfl

def coordHomeomorph (hk : 0 < k) (hd : ‖d‖ = 1) : ℂ ≃ₜ ℂ :=
  (coordCLE hk hd).toHomeomorph

@[simp] theorem coordHomeomorph_apply (hk : 0 < k) (hd : ‖d‖ = 1) (x : ℂ) :
    coordHomeomorph hk hd x = coord k d x := rfl

/-- Invertibility preserves differentiability in both directions. In particular the
formula respects the default zero derivative and needs no obstacle-interior data. -/
theorem fderiv_comp_coord (hk : 0 < k) (hd : ‖d‖ = 1) (u : Field) (x e : ℂ) :
    fderiv ℝ (u ∘ coord k d) x e = fderiv ℝ u (coord k d x) (coord k d e) := by
  change fderiv ℝ (u ∘ ⇑(coordCLE hk hd)) x e = _
  rw [ContinuousLinearEquiv.comp_right_fderiv]
  rfl

theorem second_comp_coord (hk : 0 < k) (hd : ‖d‖ = 1) (u : Field) (e x : ℂ) :
    second (u ∘ coord k d) e x = second u (coord k d e) (coord k d x) := by
  unfold second
  simp only [fderiv_comp_coord hk hd]
  exact fderiv_comp_coord hk hd (fun y => fderiv ℝ u y (coord k d e)) x e

private theorem second_as_bilinear {u : Field} {x : ℂ}
    (h : DifferentiableAt ℝ (fderiv ℝ u) x) (e : ℂ) :
    second u e x = fderiv ℝ (fderiv ℝ u) x e e := by
  unfold second
  rw [fderiv_clm_apply h (differentiableAt_const e)]
  simp

/-- The mixed terms cancel even for a real-bilinear form without symmetry. -/
private theorem bilinear_trace (B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ) (a : ℂ) :
    B a a + B (a * Complex.I) (a * Complex.I) =
      (‖a‖ : ℂ)^2 * (B 1 1 + B Complex.I Complex.I) := by
  have h₁ : a = a.re • (1 : ℂ) + a.im • Complex.I := by
    rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
  have h₂ : a * Complex.I = (-a.im) • (1 : ℂ) + a.re • Complex.I := by
    rw [Complex.real_smul, Complex.real_smul, mul_one]
    simpa only [Complex.mul_I_re, Complex.mul_I_im] using (Complex.re_add_im (a * Complex.I)).symm
  have hn : (‖a‖ : ℂ)^2 = (a.re : ℂ) * (a.re : ℂ) + (a.im : ℂ) * (a.im : ℂ) := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul]
  calc
    _ = B (a.re • (1 : ℂ) + a.im • Complex.I) (a.re • (1 : ℂ) + a.im • Complex.I) +
        B ((-a.im) • (1 : ℂ) + a.re • Complex.I) ((-a.im) • (1 : ℂ) + a.re • Complex.I) := by
          rw [← h₁, ← h₂]
    _ = _ := by
      simp only [map_add, map_smul, add_apply, smul_apply]
      simp only [hn, Complex.real_smul, Complex.ofReal_neg]
      ring

theorem Helmholtz.scale {u : Field} {D : Set ℂ} (h : Helmholtz 1 u D)
    (hD : IsOpen D) (hk : 0 < k) (hd : ‖d‖ = 1) :
    Helmholtz k (u ∘ coord k d) ((coord k d) ⁻¹' D) := by
  have hc : ContDiff ℝ 2 (coord k d) := (coordCLE hk hd).contDiff
  refine ⟨h.1.comp hc.contDiffOn (fun _ hx => hx), ?_⟩
  intro x hx
  change coord k d x ∈ D at hx
  have h₁ : ContDiffOn ℝ 1 (fderiv ℝ u) D :=
    h.1.fderiv_of_isOpen hD (by norm_num)
  have hdif := (h₁.contDiffAt (hD.mem_nhds hx)).differentiableAt one_ne_zero
  have hI : coord k d Complex.I = coord k d 1 * Complex.I := by
    simp [coord, mul_assoc]
  have hn : ‖coord k d 1‖ = k := by
    simp [coord, hd, abs_of_pos hk]
  have hp := h.2 _ hx
  rw [second_as_bilinear hdif, second_as_bilinear hdif, Complex.ofReal_one, one_pow, one_mul] at hp
  rw [second_comp_coord hk hd, second_comp_coord hk hd, hI, second_as_bilinear hdif,
    second_as_bilinear hdif, bilinear_trace, hn, Function.comp_apply, ← mul_add, hp, mul_zero]

theorem coord_radial (k r : ℝ) (d e : ℂ) :
    coord k d (↑r * e) = ↑(k * r) * (star d * e) := by
  unfold coord
  rw [Complex.ofReal_mul]
  ring

theorem planeWave_coord (k : ℝ) (d x : ℂ) :
    planeWave 1 1 (coord k d x) = planeWave k d x := by
  simp [planeWave, coord]

theorem total_coord (k : ℝ) (d : ℂ) (s : Field) :
    total k d (s ∘ coord k d) = (total 1 1 s) ∘ coord k d := by
  funext x
  simp only [total, Function.comp_apply, planeWave_coord]

theorem farTrace_coord (hk : 0 < k) (s : Field) (r : ℝ) (d e : ℂ) :
    farTrace k (s ∘ coord k d) r e =
      farTrace 1 s (k * r) (star d * e) / (Real.sqrt k : ℂ) := by
  have hq : (Real.sqrt k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hk).ne'
  unfold farTrace
  rw [Function.comp_apply, coord_radial, Real.sqrt_mul hk.le, Complex.ofReal_mul,
    Complex.ofReal_one, Complex.ofReal_mul, mul_one, mul_assoc (-Complex.I)]
  field_simp

theorem FarExpansion.scale {s F : Field} (h : FarExpansion 1 s F) (hk : 0 < k)
    (hd : ‖d‖ = 1) :
    FarExpansion k (s ∘ coord k d) (fun e => F (star d * e) / (Real.sqrt k : ℂ)) := by
  obtain ⟨C, R, hC, hR, hfar⟩ := h
  have hq := Real.sqrt_pos.2 hk
  refine ⟨C / (k * Real.sqrt k), R / k, by positivity, by positivity, ?_⟩
  intro r hr e he
  have hr' : R ≤ k * r := by rw [mul_comm]; exact (div_le_iff₀ hk).1 hr
  have he' : ‖star d * e‖ = 1 := by simp [hd, he]
  rw [farTrace_coord hk, ← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hq]
  calc
    _ ≤ (C / (k * r)) / Real.sqrt k :=
      div_le_div_of_nonneg_right (hfar _ hr' _ he') hq.le
    _ = _ := by rw [div_div, div_div, mul_right_comm k r]

theorem Sommerfeld.scale {s : Field} (h : Sommerfeld 1 s) (hk : 0 < k)
    (hd : ‖d‖ = 1) : Sommerfeld k (s ∘ coord k d) := by
  intro ε hε
  have hq := Real.sqrt_pos.2 hk
  obtain ⟨R, hR, hrad⟩ := h (ε / Real.sqrt k) (by positivity)
  refine ⟨R / k, by positivity, ?_⟩
  intro r hr e he
  have hr' : R ≤ k * r := by rw [mul_comm]; exact (div_le_iff₀ hk).1 hr
  have he' : ‖star d * e‖ = 1 := by simp [hd, he]
  have h' := (lt_div_iff₀ hq).1 (hrad _ hr' _ he')
  rw [Real.sqrt_mul hk.le, Complex.ofReal_one, mul_one] at h'
  have hdir : coord k d e = k • (star d * e) := Complex.real_smul.symm
  rw [fderiv_comp_coord hk hd, Function.comp_apply, coord_radial, hdir, map_smul,
    Complex.real_smul, mul_comm Complex.I, mul_assoc (k : ℂ), ← mul_sub, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk]
  calc
    _ = Real.sqrt k * Real.sqrt r *
        ‖fderiv ℝ s (↑(k * r) * (star d * e)) (star d * e) -
          Complex.I * s (↑(k * r) * (star d * e))‖ * Real.sqrt k := by
      conv_lhs => arg 2; arg 1; rw [← Real.sq_sqrt hk.le]
      ring
    _ < _ := h'

/-- Pull back the entire scattering problem, preserving the unit incident amplitude. -/
theorem Solution.scale {D : Set ℂ} {s F : Field} (h : Solution 1 1 D s F)
    (hk : 0 < k) (hd : ‖d‖ = 1) :
    Solution k d ((coord k d) ⁻¹' D) (s ∘ coord k d)
      (fun e => F (star d * e) / (Real.sqrt k : ℂ)) := by
  have hcl : (coord k d) ⁻¹' closure D = closure ((coord k d) ⁻¹' D) :=
    (coordHomeomorph hk hd).preimage_closure D
  have hfr : (coord k d) ⁻¹' frontier D = frontier ((coord k d) ⁻¹' D) :=
    (coordHomeomorph hk hd).preimage_frontier D
  have hc : Continuous (coord k d) := (coordHomeomorph hk hd).continuous
  refine ⟨?_, ?_, ?_, h.outgoing.scale hk hd, h.far.scale hk hd⟩
  · rw [total_coord, exterior, ← hcl]
    exact h.pde.scale (exterior_open D) hk hd
  · rw [total_coord]
    exact h.trace.comp hc.continuousOn (fun _ hx => hx)
  · intro x hx
    rw [total_coord, Function.comp_apply]
    rw [← hfr] at hx
    exact h.wall _ hx

end FPW
