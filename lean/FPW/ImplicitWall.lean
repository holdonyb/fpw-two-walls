import FPW.WallRecovery
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-!
# The analytic implicit wall

Here `Y` is the projected residual space. We invert the augmented map
`(x, v) ↦ (F (x, v), v)` and restrict its inverse to the slice `(0, v)`.
The input to this construction is the derivative in the shape variable alone.
-/

open Filter Topology
open scoped NNReal

namespace FPW

variable {X V Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem wallBlockSplit (D : X × V →L[ℝ] Y) (A : X ≃L[ℝ] Y)
    (h : ∀ x, D (x, 0) = A x) (x : X) (v : V) :
    D (x, v) = A x + D (0, v) := by
  rw [← h, ← map_add]
  simp

/-- Inverse of the triangular derivative. The off-diagonal block is unrestricted. -/
noncomputable def wallBlockEquiv (D : X × V →L[ℝ] Y) (A : X ≃L[ℝ] Y)
    (h : ∀ x, D (x, 0) = A x) : (X × V) ≃L[ℝ] (Y × V) where
  toFun p := (D p, p.2)
  invFun p := (A.symm (p.1 - D (0, p.2)), p.2)
  map_add' p q := Prod.ext (map_add D p q) rfl
  map_smul' c p := Prod.ext (map_smul D c p) rfl
  left_inv := by
    rintro ⟨x, v⟩
    apply Prod.ext
    · change A.symm (D (x, v) - D (0, v)) = x
      rw [wallBlockSplit D A h, add_sub_cancel_right, A.symm_apply_apply]
    · rfl
  right_inv := by
    rintro ⟨y, v⟩
    apply Prod.ext
    · change D (A.symm (y - D (0, v)), v) = y
      rw [wallBlockSplit D A h, A.apply_symm_apply, sub_add_cancel]
    · rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- A uniform pair of balls for the implicit solution, including room to shrink
the incident ball in the later feedback argument. -/
structure IsImplicitWall (F : X × V → Y) (v₀ : V) (G : V → X)
    (r δ : ℝ) (K : ℝ≥0) : Prop where
  shape_pos : 0 < r
  input_pos : 0 < δ
  at_base : G v₀ = 0
  analytic : AnalyticOnNhd ℝ G (Metric.ball v₀ δ)
  lipschitz : LipschitzOnWith K G (Metric.ball v₀ δ)
  small : ∀ v ∈ Metric.ball v₀ δ, ‖G v‖ < r / 2
  projected_zero : ∀ v ∈ Metric.ball v₀ δ, F (G v, v) = 0
  unique : ∀ v ∈ Metric.ball v₀ δ, ∀ x, ‖x‖ < r → F (x, v) = 0 → G v = x

variable [CompleteSpace X] [CompleteSpace V]

/-- Real analytic implicit solution for a projected wall equation. The local
inverse is constructed from the invertible partial derivative in `x`. -/
theorem implicitWall_exists {F : X × V → Y} {v₀ : V} {A : X ≃L[ℝ] Y}
    (hF : AnalyticAt ℝ F (0, v₀)) (hzero : F (0, v₀) = 0)
    (hshape : HasFDerivAt (fun x => F (x, v₀)) A.toContinuousLinearMap 0) :
    ∃ (G : V → X) (r δ : ℝ) (K : ℝ≥0), IsImplicitWall F v₀ G r δ K := by
  let D := fderiv ℝ F (0, v₀)
  have hin : HasFDerivAt (fun x : X => (x, v₀)) (ContinuousLinearMap.inl ℝ X V) 0 :=
    (hasFDerivAt_id (𝕜 := ℝ) (0 : X)).prodMk (hasFDerivAt_const v₀ 0)
  have hpartial : D.comp (ContinuousLinearMap.inl ℝ X V) = A.toContinuousLinearMap :=
    (hF.hasStrictFDerivAt.hasFDerivAt.comp (0 : X) hin).unique hshape
  have hD (x : X) : D (x, 0) = A x := DFunLike.congr_fun hpartial x
  let B := wallBlockEquiv D A hD
  let H : X × V → Y × V := fun p => (F p, p.2)
  have hH : AnalyticAt ℝ H (0, v₀) :=
    hF.prod ((ContinuousLinearMap.snd ℝ X V).analyticAt _)
  have hd : HasStrictFDerivAt H B.toContinuousLinearMap (0, v₀) :=
    hF.hasStrictFDerivAt.prodMk hasStrictFDerivAt_snd
  let ψ := hd.localInverse H B (0, v₀)
  have hbase : H (0, v₀) = (0, v₀) := Prod.ext hzero rfl
  have hψ : AnalyticAt ℝ ψ (H (0, v₀)) :=
    (hd.toOpenPartialHomeomorph H).analyticAt_symm' (i := B)
      hd.mem_toOpenPartialHomeomorph_source hH hd.hasFDerivAt.fderiv
  rw [hbase] at hψ
  let G : V → X := fun v => (ψ (0, v)).1
  have hslice := (ContinuousLinearMap.inr ℝ Y V).analyticAt v₀
  have hG : AnalyticAt ℝ G v₀ :=
    ((ContinuousLinearMap.fst ℝ X V).analyticAt _).comp (hψ.comp hslice)
  have hψ₀ : ψ (H (0, v₀)) = (0, v₀) := hd.localInverse_apply_image
  rw [hbase] at hψ₀
  have hG₀ : G v₀ = 0 := congrArg Prod.fst hψ₀
  have hrinv : ∀ᶠ z in 𝓝 (H (0, v₀)), H (ψ z) = z := hd.eventually_right_inverse
  rw [hbase] at hrinv
  have hsol : ∀ᶠ v in 𝓝 v₀, F (G v, v) = 0 := by
    filter_upwards [hslice.continuousAt.tendsto.eventually hrinv] with v hv
    have h₁ : F (ψ (0, v)) = 0 := congrArg Prod.fst hv
    have h₂ : (ψ (0, v)).2 = v := congrArg Prod.snd hv
    calc
      F (G v, v) = F (G v, (ψ (0, v)).2) := congrArg (fun w => F (G v, w)) h₂.symm
      _ = 0 := h₁
  obtain ⟨r, hr, hleft⟩ := Metric.eventually_nhds_iff.mp hd.eventually_left_inverse
  have huniq : ∀ᶠ v in 𝓝 v₀, ∀ x, ‖x‖ < r → F (x, v) = 0 → G v = x := by
    filter_upwards [Metric.ball_mem_nhds v₀ hr] with v hv
    intro x hx hroot
    have hdist : dist (x, v) (0, v₀) < r := by
      rw [Prod.dist_eq]
      exact max_lt (by simpa using hx) (Metric.mem_ball.mp hv)
    have h : ψ (H (x, v)) = (x, v) := hleft hdist
    have he : H (x, v) = (0, v) := Prod.ext hroot rfl
    rw [he] at h
    exact congrArg Prod.fst h
  have hsmall : ∀ᶠ v in 𝓝 v₀, ‖G v‖ < r / 2 := by
    apply hG.continuousAt.norm.eventually_lt_const
    simpa [hG₀] using half_pos hr
  obtain ⟨K, S, hS, hLip⟩ := hG.hasStrictFDerivAt.exists_lipschitzOnWith
  have hgood : ∀ᶠ v in 𝓝 v₀, v ∈ S ∧ AnalyticAt ℝ G v ∧ ‖G v‖ < r / 2 ∧
      F (G v, v) = 0 ∧ ∀ x, ‖x‖ < r → F (x, v) = 0 → G v = x :=
    (eventually_mem_set.mpr hS).and
      (hG.eventually_analyticAt.and (hsmall.and (hsol.and huniq)))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hgood
  refine ⟨G, r, δ, K, hr, hδ, hG₀, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun v hv => (hball (Metric.mem_ball.mp hv)).2.1
  · exact hLip.mono (fun v hv => (hball (Metric.mem_ball.mp hv)).1)
  · exact fun v hv => (hball (Metric.mem_ball.mp hv)).2.2.1
  · exact fun v hv => (hball (Metric.mem_ball.mp hv)).2.2.2.1
  · exact fun v hv => (hball (Metric.mem_ball.mp hv)).2.2.2.2

/-- At every nearby incident field, an analytic incident rotation curve and
covariance of the local projected equation recover an analytic physical wall.
The solution map and both radii are outputs of the implicit function theorem. -/
theorem implicitWall_recovered {F : X × V → Y} {v₀ : V} {A : X ≃L[ℝ] Y}
    (hF : AnalyticAt ℝ F (0, v₀)) (hzero : F (0, v₀) = 0)
    (hshape : HasFDerivAt (fun x => F (x, v₀)) A.toContinuousLinearMap 0)
    (rot : ℝ → X → X) (hnorm : ∀ α x, ‖rot α x‖ = ‖x‖)
    (a : ℝ) (ev : ℝ → X →L[ℝ] ℂ)
    (hshift : ∀ α θ x, ev θ (rot α x) = ev (θ - α) x) :
    ∃ (G : V → X) (r δ : ℝ) (K : ℝ≥0), IsImplicitWall F v₀ G r δ K ∧
      ∀ v : ℝ → V, v 0 ∈ Metric.ball v₀ δ → AnalyticAt ℝ v 0 →
        (∀ᶠ α in 𝓝 (0 : ℝ), ∀ x, ‖x‖ < r → F (x, v 0) = 0 → F (rot α x, v α) = 0) →
        AnalyticOnNhd ℝ (recoveredWall a ev (G (v 0))) Set.univ := by
  obtain ⟨G, r, δ, K, hG⟩ := implicitWall_exists hF hzero hshape
  refine ⟨G, r, δ, K, hG, ?_⟩
  intro v hv₀ hv hcov
  let solves : V → X → Prop := fun w x => ‖x‖ < r ∧ F (x, w) = 0
  have hsmall : ‖G (v 0)‖ < r :=
    (hG.small _ hv₀).trans (half_lt_self hG.shape_pos)
  have hsol : solves (v 0) (G (v 0)) := ⟨hsmall, hG.projected_zero _ hv₀⟩
  have hu : ∀ᶠ w in 𝓝 (v 0), ∀ x, ‖x‖ < r → solves w x → G w = x := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hv₀] with w hw
    exact fun x hx hs => hG.unique w hw x hx hs.2
  have hc : ∀ᶠ α in 𝓝 (0 : ℝ), ∀ x, solves (v 0) x → solves (v α) (rot α x) := by
    filter_upwards [hcov] with α hα
    exact fun x hx => ⟨(hnorm α x).trans_lt hx.1, hα x hx.1 hx.2⟩
  exact recoveredWall_analytic hv (hG.analytic _ hv₀) hsol hsmall hu hnorm hc a ev
    (fun α θ => hshift α θ _)

end FPW
