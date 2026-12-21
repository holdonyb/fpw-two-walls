import FPW.Prelude
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The residual Fourier mode and recovery of the wall

The boundary measure can be Lebesgue measure restricted to one period.
The variable `q` denotes the radial derivative after pulling the field back to
the annulus. Any arclength factor has already been incorporated into it.
In the rotation argument the local solution map is real analytic by hypothesis,
as supplied by the projected implicit function theorem.
-/

open Filter MeasureTheory Topology
open scoped ComplexConjugate

namespace FPW

/-- The first angular mode. -/
noncomputable def wallPhase (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

/-- Pointwise sign with the outward flux convention `Im (conj u * q)`. -/
theorem wallFlux_pointwise (c : ℝ) (p q : ℂ) :
    (conj ((c : ℂ) * Complex.I * p) * q).im = -c * (conj p * q).re := by
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- Integrate the imaginary part as a real function. No choice of normalization
of the angular measure is needed. -/
theorem wallFlux_real_factor (μ : Measure ℝ) (u q : ℝ → ℂ) (c : ℝ)
    (htrace : ∀ᵐ θ ∂μ, u θ = (c : ℂ) * Complex.I * wallPhase θ) :
    (∫ θ, (conj (u θ) * q θ).im ∂μ) =
      -c * (∫ θ, (conj (wallPhase θ) * q θ).re ∂μ) := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [htrace] with θ hθ
  rw [hθ]
  exact wallFlux_pointwise c (wallPhase θ) (q θ)

/-- Zero flux removes the one real coordinate left by the projected equation. -/
theorem wallResidual_real_zero (μ : Measure ℝ) (u q : ℝ → ℂ) (c : ℝ)
    (htrace : ∀ᵐ θ ∂μ, u θ = (c : ℂ) * Complex.I * wallPhase θ)
    (hproj : (∫ θ, (conj (wallPhase θ) * q θ).re ∂μ) ≠ 0)
    (hflux : (∫ θ, (conj (u θ) * q θ).im ∂μ) = 0) :
    c = 0 := by
  rw [wallFlux_real_factor μ u q c htrace] at hflux
  exact neg_eq_zero.mp ((mul_eq_zero.mp hflux).resolve_right hproj)

/-- A second formulation for a Green identity written as the imaginary part
of a complex integral. The first factor is the real wall normalization. -/
theorem wallFlux_complex_factor (μ : Measure ℝ) (u q : ℝ → ℂ) (a c : ℝ)
    (htrace : ∀ᵐ θ ∂μ, u θ = (a : ℂ) * (c : ℂ) * Complex.I * wallPhase θ) :
    (∫ θ, conj (u θ) * q θ ∂μ).im =
      -(a * c) * (∫ θ, conj (wallPhase θ) * q θ ∂μ).re := by
  have hfactor : (∫ θ, conj (u θ) * q θ ∂μ) =
      conj (((a * c : ℝ) : ℂ) * Complex.I * (1 : ℂ)) *
        (∫ θ, conj (wallPhase θ) * q θ ∂μ) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [htrace] with θ hθ
    rw [hθ]
    simp only [Complex.ofReal_mul, mul_one, map_mul]
    ring
  rw [hfactor]
  simpa only [map_one, one_mul] using
    wallFlux_pointwise (a * c) 1 (∫ θ, conj (wallPhase θ) * q θ ∂μ)

/-- In the physical normalization `a = J₁'(b)`, both `c` and the trace vanish. -/
theorem wallResidual_zero (μ : Measure ℝ) (u q : ℝ → ℂ) (a c : ℝ)
    (ha : a ≠ 0)
    (htrace : ∀ᵐ θ ∂μ, u θ = (a : ℂ) * (c : ℂ) * Complex.I * wallPhase θ)
    (hproj : (∫ θ, conj (wallPhase θ) * q θ ∂μ).re ≠ 0)
    (hflux : (∫ θ, conj (u θ) * q θ ∂μ).im = 0) :
    c = 0 ∧ (∀ᵐ θ ∂μ, u θ = 0) := by
  rw [wallFlux_complex_factor μ u q a c htrace] at hflux
  have hac : a * c = 0 := neg_eq_zero.mp ((mul_eq_zero.mp hflux).resolve_right hproj)
  have hc := (mul_eq_zero.mp hac).resolve_left ha
  refine ⟨hc, ?_⟩
  filter_upwards [htrace] with θ hθ
  rw [hθ, hc]
  simp

/-- The angular projection can be checked at a radial background exactly. -/
theorem wallPhase_conj_mul (θ : ℝ) : conj (wallPhase θ) * wallPhase θ = 1 := by
  unfold wallPhase
  rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  simp

/-- For the radial solution, the weighted outer derivative has amplitude
`b * J₁'(b)`. Its first projection is the amplitude times the total mass. -/
theorem wallProjection_base (μ : Measure ℝ) (b : ℝ) :
    (∫ θ, conj (wallPhase θ) * ((b : ℂ) * wallPhase θ) ∂μ).re =
      μ.real Set.univ * b := by
  have hconst : (fun θ => conj (wallPhase θ) * ((b : ℂ) * wallPhase θ)) =
      fun _ => (b : ℂ) := by
    funext θ
    rw [mul_left_comm, wallPhase_conj_mul, mul_one]
  rw [hconst, integral_const]
  simp

/-- A continuous projection stays nonzero on some neighbourhood of the base.
The total mass is `2π` for arclength in the angular variable on one period. -/
theorem wallProjection_near_base {A : Type*} [TopologicalSpace A] {x₀ : A}
    (μ : Measure ℝ) (hmass : μ.real Set.univ ≠ 0)
    {b : ℝ} (hb : b ≠ 0) (q : A → ℝ → ℂ)
    (hbase : ∀ θ, q x₀ θ = (b : ℂ) * wallPhase θ)
    (hcont : ContinuousAt (fun x => (∫ θ, conj (wallPhase θ) * q x θ ∂μ).re) x₀) :
    ∀ᶠ x in 𝓝 x₀, (∫ θ, conj (wallPhase θ) * q x θ ∂μ).re ≠ 0 := by
  have hne : (∫ θ, conj (wallPhase θ) * q x₀ θ ∂μ).re ≠ 0 := by
    simp only [hbase]
    rw [wallProjection_base]
    exact mul_ne_zero hmass hb
  exact hcont.tendsto.eventually (eventually_ne_nhds hne)

/-- The phase is real analytic as a map into the complex plane. -/
theorem wallPhase_analyticAt (θ : ℝ) : AnalyticAt ℝ wallPhase θ := by
  have h : AnalyticAt ℂ (fun z : ℂ => z * Complex.I) (θ : ℂ) :=
    (analyticAt_id (𝕜 := ℂ) (z := (θ : ℂ))).mul (analyticAt_const (v := Complex.I))
  have he : AnalyticAt ℝ (fun z : ℂ => Complex.exp (z * Complex.I)) (θ : ℂ) :=
    h.cexp.restrictScalars
  exact he.comp (Complex.ofRealCLM.analyticAt θ)

section Rotation

variable {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The rotation operator itself need not depend analytically on its angle.
Local uniqueness identifies its orbit on the particular solution with the
composition of two analytic maps. -/
theorem wallOrbit_analyticAt
    {v : ℝ → V} {G : V → X} {rot : ℝ → X → X} {solves : V → X → Prop} {r : ℝ}
    (hv : AnalyticAt ℝ v 0) (hG : AnalyticAt ℝ G (v 0))
    (hsol : solves (v 0) (G (v 0))) (hsmall : ‖G (v 0)‖ < r)
    (hunique : ∀ᶠ w in 𝓝 (v 0), ∀ x, ‖x‖ < r → solves w x → G w = x)
    (hnorm : ∀ α x, ‖rot α x‖ = ‖x‖)
    (hcov : ∀ᶠ α in 𝓝 (0 : ℝ), ∀ x, solves (v 0) x → solves (v α) (rot α x)) :
    AnalyticAt ℝ (fun α => rot α (G (v 0))) 0 := by
  apply (hG.comp hv).congr
  have hu := hv.continuousAt.tendsto.eventually hunique
  filter_upwards [hu, hcov] with α huα hcα
  exact huα _ ((hnorm α _).trans_lt hsmall) (hcα _ hsol)

/-- Evaluate the orbit at the fixed angle θ and substitute α = θ - t.
The evaluation maps only have to be continuous linear for each fixed angle.
No regularity of their dependence on the angle is assumed. -/
theorem wallTrace_analyticAt
    {rot : ℝ → X → X} {g : X} (ev : ℝ → X →L[ℝ] ℂ)
    (hshift : ∀ α θ, ev θ (rot α g) = ev (θ - α) g)
    (horbit : AnalyticAt ℝ (fun α => rot α g) 0) (θ : ℝ) :
    AnalyticAt ℝ (fun t => ev t g) θ := by
  have hdiff : AnalyticAt ℝ (fun t : ℝ => θ - t) θ :=
    (analyticAt_const (v := θ)).sub (analyticAt_id (𝕜 := ℝ) (z := θ))
  have h := horbit.comp_of_eq hdiff (sub_self θ)
  apply (((ev θ).analyticAt _).comp h).congr
  filter_upwards with t
  change ev θ (rot (θ - t) g) = ev t g
  rw [hshift, sub_sub_cancel]

/-- Physical boundary at any fixed radial level, including the inner endpoint. -/
noncomputable def recoveredWall (a : ℝ) (ev : ℝ → X →L[ℝ] ℂ) (g : X) (θ : ℝ) : ℂ :=
  (a : ℂ) * wallPhase θ * (1 + ev θ g)

/-- Real analyticity of the actual parametrization follows from the rotation
argument. Apply once to the inner and once to the outer evaluation family. -/
theorem recoveredWall_analytic
    {v : ℝ → V} {G : V → X} {rot : ℝ → X → X} {solves : V → X → Prop} {r : ℝ}
    (hv : AnalyticAt ℝ v 0) (hG : AnalyticAt ℝ G (v 0))
    (hsol : solves (v 0) (G (v 0))) (hsmall : ‖G (v 0)‖ < r)
    (hunique : ∀ᶠ w in 𝓝 (v 0), ∀ x, ‖x‖ < r → solves w x → G w = x)
    (hnorm : ∀ α x, ‖rot α x‖ = ‖x‖)
    (hcov : ∀ᶠ α in 𝓝 (0 : ℝ), ∀ x, solves (v 0) x → solves (v α) (rot α x))
    (a : ℝ) (ev : ℝ → X →L[ℝ] ℂ)
    (hshift : ∀ α θ, ev θ (rot α (G (v 0))) = ev (θ - α) (G (v 0))) :
    AnalyticOnNhd ℝ (recoveredWall a ev (G (v 0))) Set.univ := by
  have ho := wallOrbit_analyticAt hv hG hsol hsmall hunique hnorm hcov
  intro θ _
  have ht := wallTrace_analyticAt ev hshift ho θ
  exact ((analyticAt_const (v := (a : ℂ))).mul (wallPhase_analyticAt θ)).mul
    ((analyticAt_const (v := (1 : ℂ))).add ht)

end Rotation

end FPW
