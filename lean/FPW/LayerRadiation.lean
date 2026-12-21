import FPW.Radiation
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
namespace FPW
open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace

/-- Outgoing oscillation at unit wavenumber. -/
def layerPhase (t : ℝ) : ℂ := Complex.exp (Complex.I * (t : ℂ))

def radialKernel (H : ℝ → ℂ) : Field := fun x => H ‖x‖

/-- Single-variable input on the positive real axis. The bounds concern only the kernel. -/
structure RadialData (H : ℝ → ℂ) (γ : ℂ) : Prop where
  smooth : ContDiffOn ℝ 2 H (Ioi 0)
  ode : ∀ t : ℝ, 0 < t →
    deriv (deriv H) t + deriv H t / (t : ℂ) + H t = 0
  far : ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ t ≥ R,
    ‖H t - γ * layerPhase t / (Real.sqrt t : ℂ)‖ ≤ C / (t * Real.sqrt t) ∧
    ‖deriv H t - Complex.I * H t‖ ≤ C / (t * Real.sqrt t)

variable {α : Type*} [MeasurableSpace α]

structure LayerSource (μ : Measure α) (y ρ : α → ℂ) : Prop where
  measurable : Measurable y
  bounded : Bornology.IsBounded (range y)
  integrable : Integrable ρ μ

def layerField (μ : Measure α) (y ρ : α → ℂ) (H : ℝ → ℂ) : Field :=
  fun x => ∫ a, ρ a * H ‖x - y a‖ ∂μ

/-- Fourier density with the amplitude of the kernel, in the original source measure. -/
def layerFar (μ : Measure α) (y ρ : α → ℂ) (γ : ℂ) : Field :=
  fun e => γ * ∫ a, ρ a * layerPhase (-((star e) * y a).re) ∂μ

variable {μ : Measure α} {y ρ : α → ℂ} {H : ℝ → ℂ} {γ : ℂ}

private theorem radial_norm_deriv {x : ℂ} (hx : x ≠ 0) (e : ℂ) :
    fderiv ℝ (norm : ℂ → ℝ) x e = ⟪e, x⟫ / ‖x‖ := by
  have h := ((contDiffAt_norm ℝ (n := 1) hx).differentiableAt one_ne_zero).hasFDerivAt.pow 2
  have h' := congrArg (fun L : ℂ →L[ℝ] ℝ => L e) h.fderiv
  simp only [fderiv_norm_sq_apply, smul_apply, add_apply, innerSL_apply_apply, two_smul,
    Nat.reduceSub, pow_one, smul_eq_mul, real_inner_comm e x] at h'
  apply (eq_div_iff (norm_ne_zero_iff.mpr hx)).2
  linarith

private theorem radial_fderiv {g : ℝ → ℂ} {x : ℂ} (hx : x ≠ 0)
    (hg : DifferentiableAt ℝ g ‖x‖) (e : ℂ) :
    fderiv ℝ (radialKernel g) x e = (deriv g ‖x‖ / (‖x‖ : ℂ)) * (⟪e, x⟫ : ℂ) := by
  have hn := (contDiffAt_norm ℝ (n := 1) hx).differentiableAt one_ne_zero
  change fderiv ℝ (g ∘ norm) x e = _
  rw [(hg.hasDerivAt.hasFDerivAt.comp x hn.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, radial_norm_deriv hx, Complex.real_smul,
    Complex.ofReal_div]
  ring

private def radialFactor (H : ℝ → ℂ) (t : ℝ) : ℂ := deriv H t / (t : ℂ)

private theorem radial_factor_deriv (h : RadialData H γ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (radialFactor H) ((deriv (deriv H) t * (t : ℂ) - deriv H t) / (t : ℂ)^2) t := by
  have h₁ : ContDiffOn ℝ 1 (deriv H) (Ioi 0) :=
    h.smooth.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have h₂ := ((h₁.contDiffAt (isOpen_Ioi.mem_nhds ht)).differentiableAt one_ne_zero).hasDerivAt
  have h₃ : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 t := by
    simpa using! (Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt
  simpa [radialFactor] using! (h₂.div h₃ (Complex.ofReal_ne_zero.mpr ht.ne'))

theorem RadialData.kernel_smooth (h : RadialData H γ) :
    ContDiffOn ℝ 2 (radialKernel H) ({0} : Set ℂ)ᶜ := by
  intro x hx
  have hx' : x ≠ 0 := hx
  have hn : ContDiffAt ℝ 2 (norm : ℂ → ℝ) x := contDiffAt_norm ℝ hx'
  exact ((h.smooth.contDiffAt (isOpen_Ioi.mem_nhds (norm_pos_iff.mpr hx'))).comp x hn).contDiffWithinAt

private theorem RadialData.kernel_deriv (h : RadialData H γ) {x : ℂ} (hx : x ≠ 0) (e : ℂ) :
    fderiv ℝ (radialKernel H) x e = radialFactor H ‖x‖ * (⟪e,x⟫ : ℂ) :=
  radial_fderiv hx ((h.smooth.contDiffAt
    (isOpen_Ioi.mem_nhds (norm_pos_iff.mpr hx))).differentiableAt (by norm_num)) e

theorem RadialData.kernel_fderiv (h : RadialData H γ) {x : ℂ} (hx : x ≠ 0) (e : ℂ) :
    fderiv ℝ (radialKernel H) x e =
      deriv H ‖x‖ * ((⟪e,x⟫ / ‖x‖ : ℝ) : ℂ) := by
  rw [h.kernel_deriv hx, radialFactor, Complex.ofReal_div]
  ring

private theorem radial_second (h : RadialData H γ) {x : ℂ} (hx : x ≠ 0) (e : ℂ) :
    second (radialKernel H) e x =
      radialFactor H ‖x‖ * (⟪e,e⟫ : ℂ) +
      (deriv (radialFactor H) ‖x‖ / (‖x‖ : ℂ)) * (⟪e,x⟫ : ℂ)^2 := by
  let L : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp (innerSL ℝ e)
  have heq : (fun z => fderiv ℝ (radialKernel H) z e) =ᶠ[𝓝 x]
      (fun z => radialKernel (radialFactor H) z * L z) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with z hz
    exact h.kernel_deriv hz e
  have hf := (radial_factor_deriv h (norm_pos_iff.mpr hx)).differentiableAt
  have hg : DifferentiableAt ℝ (radialKernel (radialFactor H)) x :=
    hf.comp x ((contDiffAt_norm ℝ (n := 1) hx).differentiableAt one_ne_zero)
  unfold second
  rw [heq.fderiv_eq, fderiv_fun_mul hg L.differentiableAt, L.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, radial_fderiv hx hf]
  change radialFactor H ‖x‖ * (⟪e,e⟫ : ℂ) +
    (⟪e,x⟫ : ℂ) * (deriv (radialFactor H) ‖x‖ / (‖x‖ : ℂ) * (⟪e,x⟫ : ℂ)) = _
  ring

theorem RadialData.kernel_helmholtz (h : RadialData H γ) :
    Helmholtz 1 (radialKernel H) ({0} : Set ℂ)ᶜ := by
  refine ⟨h.kernel_smooth, ?_⟩
  intro x hx
  have h0 : x ≠ 0 := hx
  have hr := norm_pos_iff.mpr h0
  have ht : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hp : (⟪(1 : ℂ),x⟫ : ℂ)^2 + (⟪Complex.I,x⟫ : ℂ)^2 = (‖x‖ : ℂ)^2 := by
    rw [← Complex.ofReal_pow ‖x‖, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.inner, pow_two]
  rw [radial_second h h0, radial_second h h0, real_inner_self_eq_norm_sq 1,
    real_inner_self_eq_norm_sq Complex.I, norm_one, Complex.norm_I, one_pow,
    Complex.ofReal_one, one_pow, one_mul]
  have hd := (radial_factor_deriv h hr).deriv
  calc
    _ = 2 * radialFactor H ‖x‖ + (deriv (radialFactor H) ‖x‖ / (‖x‖ : ℂ)) *
        ((⟪(1 : ℂ),x⟫ : ℂ)^2 + (⟪Complex.I,x⟫ : ℂ)^2) + H ‖x‖ := by
      unfold radialKernel
      ring
    _ = deriv (deriv H) ‖x‖ + deriv H ‖x‖ / (‖x‖ : ℂ) + H ‖x‖ := by
      rw [hp, hd]
      unfold radialFactor
      field_simp
      ring
    _ = 0 := h.ode _ hr

namespace LayerSource

private def away : Set ℂ := ({0} : Set ℂ)ᶜ

private theorem away_open : IsOpen away := isClosed_singleton.isOpen_compl

omit [MeasurableSpace α] in
private theorem sub_away {x : ℂ} (hx : x ∈ exterior (range y)) {w : ℂ}
    (hw : w ∈ closure (range y)) : x - w ∈ away :=
  sub_ne_zero.mpr (fun h => hx (h.symm ▸ hw))

omit [MeasurableSpace α] in
private theorem sub_far {x : ℂ} (hx : x ∈ exterior (range y)) (a : α) :
    x - y a ∈ away := sub_away hx (subset_closure (mem_range_self a))

section Parametric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private def potential (μ : Measure α) (y ρ : α → ℂ) (f : ℂ → E) (x : ℂ) : E :=
  ∫ a, ρ a • f (x - y a) ∂μ

private theorem density_meas (src : LayerSource μ y ρ) {f : ℂ → E}
    (hf : ContinuousOn f away) {x : ℂ} (hx : x ∈ exterior (range y)) :
    AEStronglyMeasurable (fun a => ρ a • f (x - y a)) μ := by
  apply src.integrable.aestronglyMeasurable.smul
  have h : Measurable (fun a => (⟨x - y a, sub_far hx a⟩ : away)) :=
    (measurable_const.sub src.measurable).subtype_mk
  exact (hf.restrict.stronglyMeasurable.comp_measurable h).aestronglyMeasurable

private theorem density_bound (src : LayerSource μ y ρ) {f : ℂ → E}
    (hf : ContinuousOn f away) {x : ℂ} (hx : x ∈ exterior (range y)) :
    ∃ δ C : ℝ, 0 < δ ∧ Metric.closedBall x δ ⊆ exterior (range y) ∧
      ∀ a, ∀ z ∈ Metric.closedBall x δ, ‖ρ a • f (z - y a)‖ ≤ ‖ρ a‖ * C := by
  obtain ⟨δ, hδ, hsep⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp ((exterior_open _).mem_nhds hx)
  have hK := (isCompact_closedBall x δ).prod src.bounded.isCompact_closure
  have hsub : ContinuousOn (fun p : ℂ × ℂ => f (p.1 - p.2))
      (Metric.closedBall x δ ×ˢ closure (range y)) :=
    hf.comp (continuous_fst.sub continuous_snd).continuousOn
      (fun _ h => sub_away (hsep h.1) h.2)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hsub
  refine ⟨δ, C, hδ, hsep, fun a z hz => ?_⟩
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left
    (hC (z, y a) ⟨hz, subset_closure (mem_range_self a)⟩) (norm_nonneg _)

private theorem density_int (src : LayerSource μ y ρ) {f : ℂ → E}
    (hf : ContinuousOn f away) {x : ℂ} (hx : x ∈ exterior (range y)) :
    Integrable (fun a => ρ a • f (x - y a)) μ := by
  obtain ⟨δ, C, hδ, _, hb⟩ := density_bound src hf hx
  exact (src.integrable.norm.mul_const C).mono' (density_meas src hf hx)
    (ae_of_all _ fun a => hb a x (Metric.mem_closedBall_self hδ.le))

private theorem potential_continuous (src : LayerSource μ y ρ) {f : ℂ → E}
    (hf : ContinuousOn f away) :
    ContinuousOn (potential μ y ρ f) (exterior (range y)) := by
  intro x hx
  obtain ⟨δ, C, hδ, hsep, hb⟩ := density_bound src hf hx
  have hn := Metric.closedBall_mem_nhds x hδ
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_of_dominated (F := fun z a => ρ a • f (z - y a))
    _ _ (src.integrable.norm.mul_const C)
  · exact ae_of_all _ fun a =>
      continuousAt_const.smul ((hf.continuousAt (away_open.mem_nhds (sub_far hx a))).comp
        (f := fun w => w - y a) (continuousAt_id.sub continuousAt_const))
  · exact eventually_of_mem hn (fun _ hz => density_meas src hf (hsep hz))
  · exact eventually_of_mem hn (fun z hz => ae_of_all _ fun a => hb a z hz)

private theorem potential_deriv (src : LayerSource μ y ρ) {f : ℂ → E}
    (hf : ContDiffOn ℝ 1 f away) {x : ℂ} (hx : x ∈ exterior (range y)) :
    HasFDerivAt (potential μ y ρ f) (potential μ y ρ (fderiv ℝ f) x) x := by
  have hfc := hf.continuousOn
  have hdc := (hf.fderiv_of_isOpen (m := 0) away_open (by simp)).continuousOn
  obtain ⟨δ, C, hδ, hsep, hb⟩ := density_bound src hdc hx
  have hn := Metric.closedBall_mem_nhds x hδ
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun z a => ρ a • f (z - y a))
    (F' := fun z a => ρ a • fderiv ℝ f (z - y a)) hn
    (eventually_of_mem hn (fun _ hz => density_meas src hfc (hsep hz)))
    (density_int src hfc hx) (density_meas src hdc hx)
    (ae_of_all _ hb) (src.integrable.norm.mul_const C) ?_
  refine ae_of_all _ (fun a z hz => ?_)
  have hfz := (hf.contDiffAt (away_open.mem_nhds (sub_far (hsep hz) a))).differentiableAt one_ne_zero
  have ht : HasFDerivAt (fun w : ℂ => w - y a) (ContinuousLinearMap.id ℝ ℂ) z :=
    (hasFDerivAt_id z).sub_const (y a)
  exact (hfz.hasFDerivAt.comp z ht).const_smul (ρ a)


private theorem potential_C1 (src : LayerSource μ y ρ) {f : ℂ → E}
    (hf : ContDiffOn ℝ 1 f away) :
    ContDiffOn ℝ 1 (potential μ y ρ f) (exterior (range y)) := by
  have hd := (hf.fderiv_of_isOpen (m := 0) away_open (by simp)).continuousOn
  rw [← zero_add (1 : WithTop ℕ∞), contDiffOn_succ_iff_fderiv_of_isOpen (exterior_open _)]
  refine ⟨fun _ hx => (potential_deriv src hf hx).differentiableAt.differentiableWithinAt,
    by simp, contDiffOn_zero.mpr ?_⟩
  exact (potential_continuous src hd).congr fun _ hx => (potential_deriv src hf hx).fderiv

private theorem potential_C2 (src : LayerSource μ y ρ) {f : ℂ → E}
    (hf : ContDiffOn ℝ 2 f away) :
    ContDiffOn ℝ 2 (potential μ y ρ f) (exterior (range y)) := by
  have hd := hf.fderiv_of_isOpen (m := 1) away_open (by norm_num)
  have h1 : ContDiffOn ℝ 1 f away := hf.of_le (by norm_num)
  rw [← one_add_one_eq_two, contDiffOn_succ_iff_fderiv_of_isOpen (exterior_open _)]
  refine ⟨fun _ hx => (potential_deriv src h1 hx).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  exact (potential_C1 src hd).congr fun _ hx => (potential_deriv src h1 hx).fderiv

end Parametric

private theorem potential_first (src : LayerSource μ y ρ) {f : Field}
    (hf : ContDiffOn ℝ 1 f away) {x : ℂ} (hx : x ∈ exterior (range y)) (e : ℂ) :
    fderiv ℝ (potential μ y ρ f) x e =
      potential μ y ρ (fun z => fderiv ℝ f z e) x := by
  have hd := (hf.fderiv_of_isOpen (m := 0) away_open (by simp)).continuousOn
  rw [(potential_deriv src hf hx).fderiv]
  unfold potential
  rw [ContinuousLinearMap.integral_apply (density_int src hd hx)]
  rfl

private theorem first_C1 {f : Field} (hf : ContDiffOn ℝ 2 f away) (e : ℂ) :
    ContDiffOn ℝ 1 (fun z => fderiv ℝ f z e) away :=
  (hf.fderiv_of_isOpen away_open (by norm_num)).clm_apply contDiffOn_const

private theorem second_cont {f : Field} (hf : ContDiffOn ℝ 2 f away) (e : ℂ) :
    ContinuousOn (second f e) away := by
  have hd := ((first_C1 hf e).fderiv_of_isOpen (m := 0) away_open (by simp)).continuousOn
  exact hd.clm_apply continuousOn_const

private theorem potential_second (src : LayerSource μ y ρ) {f : Field}
    (hf : ContDiffOn ℝ 2 f away) {x : ℂ} (hx : x ∈ exterior (range y)) (e : ℂ) :
    second (potential μ y ρ f) e x = potential μ y ρ (second f e) x := by
  have h1 : ContDiffOn ℝ 1 f away := hf.of_le (by norm_num)
  have h : (fun z => fderiv ℝ (potential μ y ρ f) z e) =ᶠ[𝓝 x]
      potential μ y ρ (fun z => fderiv ℝ f z e) :=
    eventually_of_mem ((exterior_open _).mem_nhds hx) fun z hz => potential_first src h1 hz e
  unfold second
  rw [h.fderiv_eq]
  exact potential_first src (first_C1 hf e) hx e

private theorem potential_helmholtz (src : LayerSource μ y ρ) {f : Field}
    (hf : Helmholtz 1 f away) :
    Helmholtz 1 (potential μ y ρ f) (exterior (range y)) := by
  refine ⟨potential_C2 src hf.1, fun x hx => ?_⟩
  rw [potential_second src hf.1 hx, potential_second src hf.1 hx,
      Complex.ofReal_one, one_pow, one_mul]
  have h1 := density_int src (second_cont hf.1 1) hx
  have h2 := density_int src (second_cont hf.1 Complex.I) hx
  have h3 := density_int src hf.1.continuousOn hx
  unfold potential
  rw [← integral_add h1 h2, ← integral_add (f := fun a =>
    ρ a • second f 1 (x - y a) + ρ a • second f Complex.I (x - y a)) (h1.add h2) h3]
  have hz (a : α) := hf.2 _ (sub_far hx a)
  apply integral_eq_zero_of_ae
  refine ae_of_all _ fun a => ?_
  dsimp only [Pi.zero_apply]
  rw [← smul_add, ← smul_add]
  have ha := hz a
  rw [Complex.ofReal_one, one_pow, one_mul] at ha
  rw [ha, smul_zero]

theorem helmholtz (src : LayerSource μ y ρ) (h : RadialData H γ) :
    Helmholtz 1 (layerField μ y ρ H) (exterior (range y)) :=
  potential_helmholtz src h.kernel_helmholtz

theorem fderiv_apply (src : LayerSource μ y ρ) (h : RadialData H γ) {x : ℂ}
    (hx : x ∈ exterior (range y)) (e : ℂ) :
    fderiv ℝ (layerField μ y ρ H) x e =
      ∫ a, ρ a * fderiv ℝ (radialKernel H) (x - y a) e ∂μ :=
  potential_first src (h.kernel_smooth.of_le (by norm_num)) hx e

end LayerSource

private theorem layer_inner (e w : ℂ) : ⟪e,w⟫ = ((star e) * w).re := by
  rw [Complex.inner, mul_comm]
  rfl

private theorem layer_radial_norm {r : ℝ} {e : ℂ} (hr : 0 < r) (he : ‖e‖ = 1) :
    ‖(r : ℂ) * e‖ = r := by simp [he, abs_of_pos hr]

private theorem layer_projection {r : ℝ} {e : ℂ} (he : ‖e‖ = 1) (w : ℂ) :
    ⟪e,(r : ℂ) * e - w⟫ = r - ⟪e,w⟫ := by
  rw [inner_sub_right, ← Complex.real_smul, real_inner_smul_right, real_inner_self_eq_norm_sq,
    he, one_pow, mul_one]

private structure RayBounds (B R r t p : ℝ) : Prop where
  rpos : 0 < r
  tpos : 0 < t
  large : R ≤ t
  rmin : 1 ≤ r
  scale : r ≤ 2 * t
  phase : |t - r + p| ≤ B^2 / r
  factor : Real.sqrt r / Real.sqrt t ≤ 2
  amplitude : |Real.sqrt r / Real.sqrt t - 1| ≤ 2 * B / r
  projection : |(r - p) / t| ≤ 1
  loss : |(r - p) / t - 1| ≤ 4 * B / r

private theorem ray_estimate {B R r : ℝ} (hB : 0 < B) (hR : 0 < R)
    (hr : 2 * (B + R + 1) ≤ r) {e w : ℂ} (he : ‖e‖ = 1) (hw : ‖w‖ ≤ B) :
    RayBounds B R r ‖(r : ℂ) * e - w‖ ⟪e,w⟫ := by
  let t := ‖(r : ℂ) * e - w‖
  have hr0 : 0 < r := by linarith
  have ht : |t - r| ≤ B := by
    have h := abs_norm_sub_norm_le ((r : ℂ) * e - w) ((r : ℂ) * e)
    rw [layer_radial_norm hr0 he, sub_right_comm, sub_self, zero_sub, norm_neg] at h
    exact h.trans hw
  obtain ⟨ht₁,ht₂⟩ := abs_le.mp ht
  have ht0 : 0 < t := by linarith
  have hs : r ≤ 2 * t := by linarith
  have hsr := Real.sqrt_pos.2 hr0
  have hst := Real.sqrt_pos.2 ht0
  have hsr' := Real.sq_sqrt hr0.le
  have hst' := Real.sq_sqrt ht0.le
  have hp : |⟪e,w⟫| ≤ B := by
    simpa [he, Real.norm_eq_abs] using
      (norm_inner_le_norm (𝕜 := ℝ) e w).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
  have hid : t^2 = r^2 - 2 * r * ⟪e,w⟫ + ‖w‖^2 := by
    unfold t
    rw [norm_sub_sq_real, layer_radial_norm hr0 he, ← Complex.real_smul,
      real_inner_smul_left]
    ring
  change RayBounds B R r t ⟪e,w⟫
  refine ⟨hr0, ht0, by linarith, by linarith, hs, ?_, ?_, ?_, ?_, ?_⟩
  · have htsq : (t-r)^2 ≤ B^2 := sq_le_sq.mpr (by rwa [abs_of_pos hB])
    have hwsq : ‖w‖^2 ≤ B^2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
    rw [abs_le]
    constructor
    · rw [← neg_div, div_le_iff₀ hr0]
      nlinarith [sq_nonneg (t-r), sq_nonneg ‖w‖]
    · rw [le_div_iff₀ hr0]
      nlinarith [sq_nonneg (t-r), sq_nonneg ‖w‖]
  · rw [div_le_iff₀ hst]
    nlinarith
  · have hp' : 0 < Real.sqrt t * (Real.sqrt r + Real.sqrt t) := by positivity
    have heq : |Real.sqrt r / Real.sqrt t - 1| *
        (Real.sqrt t * (Real.sqrt r + Real.sqrt t)) = |r-t| := by
      rw [← abs_of_pos hp', ← abs_mul]
      congr 1
      field_simp
      nlinarith
    have hscale : r ≤ 2 * (Real.sqrt t * (Real.sqrt r + Real.sqrt t)) := by
      nlinarith [mul_nonneg hst.le hsr.le]
    rw [le_div_iff₀ hr0]
    rw [abs_sub_comm r t] at heq
    exact (mul_le_mul_of_nonneg_left hscale (abs_nonneg _)).trans
      (by rw [mul_left_comm, heq]; exact mul_le_mul_of_nonneg_left ht (by norm_num))
  · have h := norm_inner_le_norm (𝕜 := ℝ) e ((r : ℂ) * e - w)
    rw [Real.norm_eq_abs, layer_projection he, he, one_mul] at h
    rw [abs_div, abs_of_pos ht0, div_le_iff₀ ht0, one_mul]
    exact h
  · have hnp := abs_le.mp hp
    rw [div_sub_one ht0.ne', abs_div, abs_of_pos ht0]
    calc
      _ ≤ 2 * B / t := div_le_div_of_nonneg_right
        (abs_le.mpr ⟨by linarith, by linarith⟩) ht0.le
      _ ≤ 4 * B / r := by
        rw [div_le_div_iff₀ ht0 hr0]
        nlinarith [mul_le_mul_of_nonneg_left hs hB.le]

@[simp] theorem norm_layerPhase (t : ℝ) : ‖layerPhase t‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal t

private theorem layerPhase_add (a b : ℝ) :
    layerPhase (a + b) = layerPhase a * layerPhase b := by
  simp only [layerPhase, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem layerPhase_lip (a b : ℝ) :
    ‖layerPhase a - layerPhase b‖ ≤ |a - b| := by
  have he : layerPhase a - layerPhase b =
      (layerPhase (a - b) - 1) * layerPhase b := by
    rw [sub_mul, one_mul, ← layerPhase_add, sub_add_cancel]
  rw [he, norm_mul, norm_layerPhase, mul_one, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private theorem RayBounds.rem {B R C r t p : ℝ} (h : RayBounds B R r t p)
    (hC : 0 < C) {z : ℂ} (hz : ‖z‖ ≤ C / (t * Real.sqrt t)) :
    Real.sqrt r * ‖z‖ ≤ 4 * C / r := by
  have ht := h.tpos
  have hr := h.rpos
  calc
    _ ≤ Real.sqrt r * (C / (t * Real.sqrt t)) :=
      mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg _)
    _ = Real.sqrt r / Real.sqrt t * (C / t) := by
      simp only [div_eq_mul_inv, mul_inv]
      ring
    _ ≤ 2 * (C / t) := mul_le_mul_of_nonneg_right h.factor (by positivity)
    _ ≤ _ := by
      rw [← mul_div_assoc, div_le_div_iff₀ ht hr]
      nlinarith [mul_le_mul_of_nonneg_left h.scale hC.le]

private theorem RayBounds.amplitude_bound {B R C r t p : ℝ} (h : RayBounds B R r t p)
    (hC : 0 < C) {z γ : ℂ}
    (hz : ‖z - γ * layerPhase t / (Real.sqrt t : ℂ)‖ ≤ C / (t * Real.sqrt t)) :
    Real.sqrt r * ‖z‖ ≤ 4 * C + 2 * ‖γ‖ := by
  let u := γ * layerPhase t / (Real.sqrt t : ℂ)
  have h₁ : ‖z‖ ≤ ‖z - u‖ + ‖u‖ := by linarith [norm_sub_norm_le z u]
  have h₂ : Real.sqrt r * ‖u‖ ≤ 2 * ‖γ‖ := by
    unfold u
    rw [norm_div, norm_mul, norm_layerPhase, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg t), ← mul_div_assoc, mul_comm _ ‖γ‖, mul_div_assoc, mul_comm ‖γ‖]
    exact mul_le_mul_of_nonneg_right h.factor (norm_nonneg _)
  have h₃ : 4 * C / r ≤ 4 * C := div_le_self (by positivity) h.rmin
  refine (mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg _)).trans ?_
  rw [mul_add]
  exact add_le_add ((h.rem hC hz).trans h₃) h₂

private theorem RayBounds.far {B R C r t p : ℝ} (h : RayBounds B R r t p)
    (hC : 0 < C) {z γ : ℂ}
    (hz : ‖z - γ * layerPhase t / (Real.sqrt t : ℂ)‖ ≤ C / (t * Real.sqrt t)) :
    ‖(Real.sqrt r : ℂ) * layerPhase (-r) * z - γ * layerPhase (-p)‖ ≤
      (4 * C + ‖γ‖ * (2 * B + B^2)) / r := by
  let u := z - γ * layerPhase t / (Real.sqrt t : ℂ)
  have hph : layerPhase (-r) * layerPhase t = layerPhase (t-r) := by
    rw [← layerPhase_add, sub_eq_neg_add]
  have h₁ : ‖(Real.sqrt r : ℂ) * layerPhase (-r) * u‖ ≤ 4 * C / r := by
    rw [norm_mul, norm_mul, norm_layerPhase, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg r)]
    exact h.rem hC hz
  have h₂ : ‖(↑(Real.sqrt r / Real.sqrt t - 1) : ℂ) * layerPhase (t-r) +
      (layerPhase (t-r) - layerPhase (-p))‖ ≤ 2 * B / r + B^2 / r := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ((layerPhase_lip _ _).trans ?_))
    · rw [norm_mul, norm_layerPhase, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact h.amplitude
    · rw [sub_neg_eq_add]
      exact h.phase
  have heq : (Real.sqrt r : ℂ) * layerPhase (-r) * z - γ * layerPhase (-p) =
      (Real.sqrt r : ℂ) * layerPhase (-r) * u +
        γ * ((↑(Real.sqrt r / Real.sqrt t - 1) : ℂ) * layerPhase (t-r) +
          (layerPhase (t-r) - layerPhase (-p))) := by
    unfold u
    rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one, ← hph]
    ring
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul γ, add_div, mul_div_assoc ‖γ‖, add_div]
  exact add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))

/-- A uniform pointwise translated far-field estimate without a derivative hypothesis. -/
theorem layer_point_far {B R C r : ℝ} (hB : 0 < B) (hR : 0 < R) (hC : 0 < C)
    (hr : 2 * (B + R + 1) ≤ r) {e w : ℂ} (he : ‖e‖ = 1) (hw : ‖w‖ ≤ B)
    {H : ℝ → ℂ} {γ : ℂ}
    (h : ∀ t, R ≤ t → ‖H t - γ * layerPhase t / (Real.sqrt t : ℂ)‖ ≤
      C / (t * Real.sqrt t)) :
    ‖(Real.sqrt r : ℂ) * layerPhase (-r) * H ‖(r : ℂ) * e - w‖ -
      γ * layerPhase (-((star e) * w).re)‖ ≤ (4 * C + ‖γ‖ * (2 * B + B^2)) / r := by
  have hb := ray_estimate hB hR hr he hw
  rw [← layer_inner]
  exact hb.far hC (h _ hb.large)

private theorem RayBounds.outgoing {B R C r t p : ℝ} (h : RayBounds B R r t p)
    (hC : 0 < C) {z z' γ : ℂ}
    (hz : ‖z - γ * layerPhase t / (Real.sqrt t : ℂ)‖ ≤ C / (t * Real.sqrt t))
    (hz' : ‖z' - Complex.I * z‖ ≤ C / (t * Real.sqrt t)) :
    Real.sqrt r * ‖(↑((r-p)/t) : ℂ) * z' - Complex.I * z‖ ≤
      (4 * C + 4 * B * (4 * C + 2 * ‖γ‖)) / r := by
  let a := (r-p)/t
  have ha : ‖(a : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact h.projection
  have he : (a : ℂ) * z' - Complex.I * z =
      (a : ℂ) * (z' - Complex.I * z) + (↑(a-1) : ℂ) * (Complex.I * z) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have h₁ : Real.sqrt r * ‖(a : ℂ) * (z' - Complex.I * z)‖ ≤ 4 * C / r := by
    rw [norm_mul]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)) (h.rem hC hz')
    exact mul_le_of_le_one_left (norm_nonneg _) ha
  have h₂ : Real.sqrt r * ‖(↑(a-1) : ℂ) * (Complex.I * z)‖ ≤
      4 * B / r * (4 * C + 2 * ‖γ‖) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I,
      one_mul, mul_left_comm]
    exact mul_le_mul h.loss (h.amplitude_bound hC hz) (by positivity)
      ((abs_nonneg _).trans h.loss)
  change Real.sqrt r * ‖(a : ℂ) * z' - Complex.I * z‖ ≤ _
  rw [he]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.sqrt_nonneg _)).trans ?_
  rw [mul_add, add_div]
  rw [div_mul_eq_mul_div] at h₂
  exact add_le_add h₁ h₂

namespace LayerSource

private theorem bound (src : LayerSource μ y ρ) :
    ∃ B : ℝ, 0 < B ∧ ∀ x ∈ closure (range y), ‖x‖ < B := by
  obtain ⟨b, hb⟩ := src.bounded.closure.subset_ball (0 : ℂ)
  refine ⟨|b| + 1, by positivity, fun x hx => ?_⟩
  have h : ‖x‖ < b := by simpa using hb hx
  linarith [le_abs_self b]

private theorem phase_integrable (src : LayerSource μ y ρ) (e : ℂ) :
    Integrable (fun a => ρ a * layerPhase (-((star e) * y a).re)) μ := by
  have hm : Continuous (fun z : ℂ => layerPhase (-((star e) * z).re)) := by
    unfold layerPhase
    fun_prop
  apply src.integrable.norm.mono'
    (src.integrable.aestronglyMeasurable.mul
      (hm.stronglyMeasurable.comp_measurable src.measurable).aestronglyMeasurable)
  exact ae_of_all _ fun a => by simp

private theorem integral_bound (src : LayerSource μ y ρ) {f g : α → ℂ} {c d : ℂ}
    {A r : ℝ} (hf : Integrable (fun a => ρ a * f a) μ)
    (hg : Integrable (fun a => ρ a * g a) μ)
    (hb : ∀ a, ‖c * f a - d * g a‖ ≤ A / r) :
    ‖c * (∫ a, ρ a * f a ∂μ) - d * (∫ a, ρ a * g a ∂μ)‖ ≤
      (∫ a, ‖ρ a‖ ∂μ) * A / r := by
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_sub (hf.const_mul c) (hg.const_mul d)]
  refine (norm_integral_le_of_norm_le (src.integrable.norm.mul_const (A/r)) ?_).trans_eq ?_
  · refine ae_of_all _ fun a => ?_
    rw [mul_left_comm c, mul_left_comm d, ← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left (hb a) (norm_nonneg _)
  · rw [integral_mul_const, mul_div_assoc]

theorem wave_integrable (src : LayerSource μ y ρ) (h : RadialData H γ) {x : ℂ}
    (hx : x ∈ exterior (range y)) :
    Integrable (fun a => ρ a * H ‖x - y a‖) μ :=
  density_int src h.kernel_smooth.continuousOn hx

theorem derivative_integrable (src : LayerSource μ y ρ) (h : RadialData H γ)
    {x : ℂ} (hx : x ∈ exterior (range y)) (e : ℂ) :
    Integrable (fun a => ρ a * fderiv ℝ (radialKernel H) (x - y a) e) μ :=
  density_int src (first_C1 h.kernel_smooth e).continuousOn hx


omit [MeasurableSpace α] in
private theorem ray_mem {B R r : ℝ} (hB : 0 < B) (hR : 0 < R)
    (hby : ∀ x ∈ closure (range y), ‖x‖ < B) (hr : 2 * (B + R + 1) ≤ r)
    {e : ℂ} (he : ‖e‖ = 1) : (r : ℂ) * e ∈ exterior (range y) := by
  intro hx
  have h := hby _ hx
  rw [layer_radial_norm (by linarith) he] at h
  linarith

theorem farExpansion (src : LayerSource μ y ρ) (h : RadialData H γ) :
    FarExpansion 1 (layerField μ y ρ H) (layerFar μ y ρ γ) := by
  obtain ⟨B, hB, hby⟩ := src.bound
  obtain ⟨C, R, hC, hR, hh⟩ := h.far
  let A := 4 * C + ‖γ‖ * (2 * B + B^2)
  let K := (∫ a, ‖ρ a‖ ∂μ) * A
  refine ⟨|K|+1, 2 * (B+R+1), by positivity, by positivity, ?_⟩
  intro r hr e he
  have hr0 : 0 < r := by linarith
  have hx := ray_mem hB hR hby hr he
  unfold farTrace layerField layerFar
  rw [Complex.ofReal_one, mul_one, neg_mul, ← mul_neg, ← Complex.ofReal_neg]
  refine le_trans (b := K / r) ?_
    (div_le_div_of_nonneg_right (by linarith [le_abs_self K]) hr0.le)
  apply integral_bound src (src.wave_integrable h hx) (src.phase_integrable e)
    (A := A) (r := r) (c := (Real.sqrt r : ℂ) * layerPhase (-r)) (d := γ)
    (f := fun a => H ‖(r : ℂ) * e - y a‖)
    (g := fun a => layerPhase (-((star e) * y a).re))
  intro a
  have hb := ray_estimate hB hR hr he (hby _ (subset_closure (mem_range_self a))).le
  rw [← layer_inner]
  exact hb.far hC (hh _ hb.large).1

theorem sommerfeld (src : LayerSource μ y ρ) (h : RadialData H γ) :
    Sommerfeld 1 (layerField μ y ρ H) := by
  obtain ⟨B, hB, hby⟩ := src.bound
  obtain ⟨C, R, hC, hR, hh⟩ := h.far
  let A := 4 * C + 4 * B * (4 * C + 2 * ‖γ‖)
  let K := (∫ a, ‖ρ a‖ ∂μ) * A
  intro ε hε
  refine ⟨max (2 * (B+R+1)) (K/ε+1), by positivity, ?_⟩
  intro r hr e he
  have hr' := (le_max_left _ _).trans hr
  have hKr := (le_max_right _ _).trans hr
  have hr0 : 0 < r := by linarith
  have hlt : K / r < ε := by
    rw [div_lt_iff₀ hr0, mul_comm]
    exact (div_lt_iff₀ hε).mp (by linarith)
  have hx := ray_mem hB hR hby hr' he
  rw [Complex.ofReal_one, mul_one, src.fderiv_apply h hx]
  refine lt_of_le_of_lt ?_ hlt
  let f := fun a => fderiv ℝ (radialKernel H) ((r : ℂ) * e - y a) e
  let g := fun a => H ‖(r : ℂ) * e - y a‖
  have hbound : ∀ a, ‖(Real.sqrt r : ℂ) * f a - ((Real.sqrt r : ℂ) * Complex.I) * g a‖
      ≤ A / r := by
    intro a
    have hb := ray_estimate hB hR hr' he (hby _ (subset_closure (mem_range_self a))).le
    have hne := norm_pos_iff.mp hb.tpos
    have hd : f a = (↑((r - ⟪e,y a⟫) / ‖(r : ℂ) * e - y a‖) : ℂ) *
        deriv H ‖(r : ℂ) * e - y a‖ := by
      unfold f
      rw [h.kernel_deriv hne, layer_projection he, Complex.ofReal_div]
      unfold radialFactor
      ring
    rw [mul_assoc _ Complex.I, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.sqrt_pos.2 hr0), hd]
    exact hb.outgoing hC (hh _ hb.large).1 (hh _ hb.large).2
  have hint := integral_bound src (src.derivative_integrable h hx e) (src.wave_integrable h hx)
    (f := f) (g := g) (c := (Real.sqrt r : ℂ)) (d := (Real.sqrt r : ℂ) * Complex.I)
    (A := A) (r := r) hbound
  rw [mul_assoc _ Complex.I, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.sqrt_pos.2 hr0)] at hint
  exact hint

/-- Interior compact sources yield the trace on the entire closed exterior. -/
theorem radiator {D : Set ℂ} (src : LayerSource μ y ρ) (h : RadialData H γ)
    (hD : closure (range y) ⊆ D) :
    Radiator 1 D (layerField μ y ρ H) (layerFar μ y ρ γ) := by
  have hsub : exterior D ⊆ exterior (range y) :=
    exterior_anti (subset_closure.trans hD)
  exact ⟨(src.helmholtz h).mono hsub,
    (src.helmholtz h).1.continuousOn.mono (compl_subset_compl.mpr hD),
    src.sommerfeld h, src.farExpansion h⟩

/-- For sources on the wall, boundary continuity is a separate local question. -/
theorem radiator_of_continuousOn {D : Set ℂ} (src : LayerSource μ y ρ) (h : RadialData H γ)
    (hD : range y ⊆ closure D) (hc : ContinuousOn (layerField μ y ρ H) Dᶜ) :
    Radiator 1 D (layerField μ y ρ H) (layerFar μ y ρ γ) := by
  have hsub : exterior D ⊆ exterior (range y) :=
    compl_subset_compl.mpr (closure_minimal hD isClosed_closure)
  exact ⟨(src.helmholtz h).mono hsub, hc, src.sommerfeld h, src.farExpansion h⟩

end LayerSource


end FPW
