import FPW.Prelude

noncomputable section

namespace FPW

def planeWave (k : ℝ) (d x : ℂ) : ℂ :=
  Complex.exp (Complex.I * ((k * ((star d) * x).re : ℝ) : ℂ))

/-- The ambient second derivative along a real direction in the complex plane. -/
def second (u : ℂ → ℂ) (e x : ℂ) : ℂ :=
  fderiv ℝ (fun y => fderiv ℝ u y e) x e

def Helmholtz (k : ℝ) (u : ℂ → ℂ) (D : Set ℂ) : Prop :=
  ContDiffOn ℝ 2 u D ∧
    ∀ x ∈ D, second u 1 x + second u Complex.I x + (k : ℂ)^2 * u x = 0

/-- Real-linear phase of a plane wave, including the imaginary unit. -/
def planePhase (k : ℝ) (d : ℂ) : ℂ →L[ℝ] ℂ :=
  Complex.I • Complex.ofRealCLM.comp
    (k • Complex.reCLM.comp (star d • ContinuousLinearMap.id ℝ ℂ))

theorem planePhase_apply (k : ℝ) (d e : ℂ) :
    planePhase k d e = Complex.I * ((k * ((star d) * e).re : ℝ) : ℂ) := rfl

@[simp] theorem norm_planeWave (k : ℝ) (d x : ℂ) : ‖planeWave k d x‖ = 1 := by
  simp [planeWave, Complex.norm_exp]

theorem planeWave_ne_zero (k : ℝ) (d x : ℂ) : planeWave k d x ≠ 0 :=
  Complex.exp_ne_zero _

theorem contDiff_planeWave (k : ℝ) (d : ℂ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (planeWave k d) :=
  (planePhase k d).contDiff.cexp

theorem hasFDerivAt_planeWave (k : ℝ) (d x : ℂ) :
    HasFDerivAt (planeWave k d) (planeWave k d x • planePhase k d) x :=
  (planePhase k d).hasFDerivAt.cexp

theorem fderiv_planeWave_apply (k : ℝ) (d e x : ℂ) :
    fderiv ℝ (planeWave k d) x e = planeWave k d x * planePhase k d e := by
  rw [(hasFDerivAt_planeWave k d x).fderiv]
  rfl

theorem second_planeWave (k : ℝ) (d e x : ℂ) :
    second (planeWave k d) e x = (planePhase k d e)^2 * planeWave k d x := by
  unfold second
  simp only [fderiv_planeWave_apply]
  rw [((hasFDerivAt_planeWave k d x).mul_const (planePhase k d e)).fderiv]
  simp only [smul_apply, smul_eq_mul]
  ring

theorem planePhase_sq_add (k : ℝ) {d : ℂ} (hd : ‖d‖ = 1) :
    (planePhase k d 1)^2 + (planePhase k d Complex.I)^2 = -(k : ℂ)^2 := by
  have h : (d.re : ℂ)^2 + (d.im : ℂ)^2 = 1 := by
    have h' : d.re * d.re + d.im * d.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hd, one_pow]
    simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_one, pow_two] using
      congrArg Complex.ofReal h'
  simp [planePhase_apply, mul_pow]
  linear_combination -(k : ℂ)^2 * h

theorem planeWave_helmholtz (k : ℝ) {d : ℂ} (hd : ‖d‖ = 1) (D : Set ℂ) :
    Helmholtz k (planeWave k d) D := by
  refine ⟨(contDiff_planeWave k d).contDiffOn, ?_⟩
  intro x _
  rw [second_planeWave, second_planeWave, ← add_mul, planePhase_sq_add k hd]
  ring

section Linearity

open Filter Topology

variable {k : ℝ} {u v : ℂ → ℂ} {D E : Set ℂ}

theorem Helmholtz.mono (hu : Helmholtz k u D) (hED : E ⊆ D) :
    Helmholtz k u E :=
  ⟨hu.1.mono hED, fun x hx => hu.2 x (hED hx)⟩

private theorem diff_fderiv_apply (hu : ContDiffOn ℝ 2 u D)
    (hD : IsOpen D) {x : ℂ} (hx : x ∈ D) (e : ℂ) :
    DifferentiableAt ℝ (fun y => fderiv ℝ u y e) x := by
  have h : ContDiffOn ℝ 1 (fderiv ℝ u) D :=
    hu.fderiv_of_isOpen hD (by norm_num)
  exact ((h.contDiffAt (hD.mem_nhds hx)).clm_apply contDiffAt_const).differentiableAt one_ne_zero

/-- On an open set, the regularity supplies ambient derivatives near each point. -/
theorem second_add (hu : ContDiffOn ℝ 2 u D) (hv : ContDiffOn ℝ 2 v D)
    (hD : IsOpen D) (e : ℂ) {x : ℂ} (hx : x ∈ D) :
    second (fun y => u y + v y) e x = second u e x + second v e x := by
  have h :
      (fun y => fderiv ℝ (fun z => u z + v z) y e) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ u y e + fderiv ℝ v y e) := by
    filter_upwards [hD.mem_nhds hx] with y hy
    rw [fderiv_fun_add ((hu.contDiffAt (hD.mem_nhds hy)).differentiableAt (by norm_num))
      ((hv.contDiffAt (hD.mem_nhds hy)).differentiableAt (by norm_num))]
    rfl
  unfold second
  rw [h.fderiv_eq, fderiv_fun_add (diff_fderiv_apply hu hD hx e) (diff_fderiv_apply hv hD hx e)]
  rfl

theorem second_const_mul (hu : ContDiffOn ℝ 2 u D)
    (hD : IsOpen D) (c e : ℂ) {x : ℂ} (hx : x ∈ D) :
    second (fun y => c * u y) e x = c * second u e x := by
  have h :
      (fun y => fderiv ℝ (fun z => c * u z) y e) =ᶠ[𝓝 x]
      (fun y => c * fderiv ℝ u y e) := by
    filter_upwards [hD.mem_nhds hx] with y hy
    rw [fderiv_const_mul ((hu.contDiffAt (hD.mem_nhds hy)).differentiableAt (by norm_num))]
    rfl
  unfold second
  rw [h.fderiv_eq, fderiv_const_mul (diff_fderiv_apply hu hD hx e)]
  rfl

theorem Helmholtz.add (hu : Helmholtz k u D) (hv : Helmholtz k v D) (hD : IsOpen D) :
    Helmholtz k (fun x => u x + v x) D := by
  refine ⟨hu.1.add hv.1, ?_⟩
  intro x hx
  rw [second_add hu.1 hv.1 hD 1 hx, second_add hu.1 hv.1 hD Complex.I hx]
  calc
    _ = (second u 1 x + second u Complex.I x + (k : ℂ)^2 * u x) +
        (second v 1 x + second v Complex.I x + (k : ℂ)^2 * v x) := by ring
    _ = 0 := by rw [hu.2 x hx, hv.2 x hx, add_zero]

theorem Helmholtz.const_mul (hu : Helmholtz k u D) (hD : IsOpen D) (c : ℂ) :
    Helmholtz k (fun x => c * u x) D := by
  refine ⟨contDiffOn_const.mul hu.1, ?_⟩
  intro x hx
  rw [second_const_mul hu.1 hD c 1 hx, second_const_mul hu.1 hD c Complex.I hx]
  calc
    _ = c * (second u 1 x + second u Complex.I x + (k : ℂ)^2 * u x) := by ring
    _ = 0 := by rw [hu.2 x hx, mul_zero]

theorem Helmholtz.sub (hu : Helmholtz k u D) (hv : Helmholtz k v D) (hD : IsOpen D) :
    Helmholtz k (fun x => u x - v x) D := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hu.add (hv.const_mul hD (-1)) hD

/-- Scaling commutes with the ambient derivative even where it is defined to be zero. -/
theorem second_smul (c : ℂ) (u : ℂ → ℂ) (e x : ℂ) :
    second (c • u) e x = c * second u e x := by
  unfold second
  rw [fderiv_const_smul_field]
  change (fderiv ℝ (c • (fun y => fderiv ℝ u y e)) x) e = _
  rw [fderiv_const_smul_field]
  rfl

theorem Helmholtz.smul (hu : Helmholtz k u D) (c : ℂ) :
    Helmholtz k (c • u) D := by
  refine ⟨contDiffOn_const.mul hu.1, ?_⟩
  intro x hx
  rw [second_smul, second_smul, Pi.smul_apply, smul_eq_mul]
  calc
    _ = c * (second u 1 x + second u Complex.I x + (k : ℂ)^2 * u x) := by ring
    _ = 0 := by rw [hu.2 x hx, mul_zero]

theorem Helmholtz.neg (hu : Helmholtz k u D) :
    Helmholtz k (fun x => -u x) D := by
  simpa only [neg_one_smul, Pi.neg_def] using hu.smul (-1)

theorem Helmholtz.zero (k : ℝ) (D : Set ℂ) :
    Helmholtz k (fun _ => 0) D := by
  refine ⟨contDiffOn_const, ?_⟩
  intro x _
  simp [second]

theorem second_congr {x : ℂ} (h : u =ᶠ[𝓝 x] v) (e : ℂ) :
    second u e x = second v e x := by
  have h' : (fun y => fderiv ℝ u y e) =ᶠ[𝓝 x] (fun y => fderiv ℝ v y e) :=
    (h.fderiv (𝕜 := ℝ)).mono fun y hy => congrArg (fun A : ℂ →L[ℝ] ℂ => A e) hy
  unfold second
  rw [h'.fderiv_eq]

/-- Transfer the equation between functions that coincide on the open domain. -/
theorem Helmholtz.congr (hu : Helmholtz k u D) (hD : IsOpen D) (h : Set.EqOn u v D) :
    Helmholtz k v D := by
  refine ⟨hu.1.congr (fun x hx => (h hx).symm), ?_⟩
  intro x hx
  have h' : v =ᶠ[𝓝 x] u :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨D, hD.mem_nhds hx, h.symm⟩
  rw [second_congr h' 1, second_congr h' Complex.I, ← h hx]
  exact hu.2 x hx

end Linearity

end FPW
