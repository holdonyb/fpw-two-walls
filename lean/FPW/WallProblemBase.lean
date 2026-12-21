import FPW.WallProblemPhi
import FPW.RegularEvaluation
import FPW.BesselWave

/-!
# Base cylinder and local Helmholtz data

The incident field is required only in the region of the cylinder.
At the circular base, agreement with the Bessel field near the middle
circle determines both the zero trace and the nonzero radial projection.
-/

noncomputable section

namespace FPW.WallProblem

open Set Filter Topology Metric ModeBanach

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem base_radial (r : ℝ) (hr : 0 < r) (θ : ℝ) :
    besselV0 ((r : ℂ) * wallPhase θ) = (besselJ1 r : ℂ) * wallPhase θ := by
  have h : ‖(r : ℂ) * wallPhase θ‖ = r := by
    rw [norm_mul, show ‖wallPhase θ‖ = 1 from norm_oscExp θ, mul_one, Complex.norm_of_nonneg hr.le]
  rw [besselV0, h, div_eq_iff (Complex.ofReal_ne_zero.mpr hr.ne')]
  ring

private theorem mean_first_mode (z : ℂ) :
    RegularFourier.mean 1 (fun t => z * wallPhase t) = z := by
  have he (t : ℝ) : RegularFourier.weight 1 t * (z * wallPhase t) = z := by
    change oscExp (-(↑(1 : ℤ) : ℝ) * t) * (z * oscExp t) = z
    rw [mul_left_comm, ← oscExp_add]
    simp [oscExp]
  have hπ : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  unfold RegularFourier.mean
  simp only [he, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
  exact mul_div_cancel_left₀ _ hπ

variable (w : WallProblem V)

/-- Agreement on a finite radial collar of the middle circle. -/
def BaseCollar : Prop :=
  ∃ D : ℝ, w.b < D ∧
    ∀ X : ℂ, w.a < ‖X‖ → ‖X‖ < D → w.total (0,w.v₀) X = besselV0 X

theorem base_profile (ha : 0 < w.a) (hab : w.a < w.b) (hL : 0 < w.L)
    (hb : w.a * Real.exp w.L = w.b) (hq : 4 ≤ w.s) (h : w.BaseCollar) :
    ∀ᶠ x in 𝓝 w.L, ∀ θ, w.U (0,w.v₀) x θ =
      (besselJ1 (w.a * Real.exp x) : ℂ) * wallPhase θ := by
  obtain ⟨D,hD,hbase⟩ := h
  have hc : Continuous (fun x => w.a * Real.exp x) := by fun_prop
  have hmem : ∀ᶠ x in 𝓝 w.L, w.a * Real.exp x ∈ Ioo w.a D :=
    hc.continuousAt (isOpen_Ioo.mem_nhds (by rw [hb]; exact ⟨hab,hD⟩))
  filter_upwards [hmem, Icc_mem_nhds hL (by linarith : w.L < 2*w.L)] with x hx hx'
  intro θ
  have hpos := ha.trans hx.1
  have hn : ‖((w.a * Real.exp x : ℝ) : ℂ) * wallPhase θ‖ = w.a * Real.exp x := by
    rw [norm_mul, show ‖wallPhase θ‖ = 1 from norm_oscExp θ, mul_one,
      Complex.norm_of_nonneg hpos.le]
  change w.total (0,w.v₀) (WarpCylinder.P _ (WarpCylinder.coeff _ _ 0)
    (WarpCylinder.coord x θ)) = _
  rw [WarpCylinder.P_slice _ _ hq hx', recoveredWall, map_zero, add_zero, mul_one,
    hbase _ (hn.symm ▸ hx.1) (hn.symm ▸ hx.2), base_radial _ hpos]

theorem base_outer_trace (ha : 0 < w.a) (hab : w.a < w.b) (hL : 0 < w.L)
    (hb : w.a * Real.exp w.L = w.b) (hq : 4 ≤ w.s) (h : w.BaseCollar)
    (hz : besselJ1 w.b = 0) :
    ∀ t, w.total (0,w.v₀) (w.outer 0 t) = 0 := by
  intro t
  have he := (w.base_profile ha hab hL hb hq h).self_of_nhds t
  rw [w.outer_value hL hb hq, hb, hz, Complex.ofReal_zero, zero_mul] at he
  exact he

/-- The physical direction is x = log(r/a), hence the factor b. -/
theorem base_slope (ha : 0 < w.a) (hab : w.a < w.b) (hL : 0 < w.L)
    (hb : w.a * Real.exp w.L = w.b) (hq : 4 ≤ w.s) (h : w.BaseCollar)
    (hc : w.Cylinder (0,w.v₀)) :
    w.du (0,w.v₀) 1 w.L = ((w.b * deriv besselJ1 w.b : ℝ) : ℂ) := by
  have hm : w.u (0,w.v₀) 1 =ᶠ[𝓝 w.L]
      (fun x => (besselJ1 (w.a * Real.exp x) : ℂ)) := by
    filter_upwards [w.base_profile ha hab hL hb hq h] with x hx
    change RegularFourier.mean 1 (w.U (0,w.v₀) x) = _
    rw [funext hx, mean_first_mode]
  have hrad := (Real.hasDerivAt_exp w.L).const_mul w.a
  have hj := (hasDerivAt_besselJ1_integral (w.a * Real.exp w.L)).differentiableAt.hasDerivAt
  have hz : HasDerivAt (fun x => (besselJ1 (w.a * Real.exp x) : ℂ))
      ((w.b * deriv besselJ1 w.b : ℝ) : ℂ) w.L := by
    simpa only [Function.comp_def, hb, mul_comm] using (hj.comp w.L hrad).ofReal_comp
  have hsub : WallModes.region (2*w.L) ⊆ WallModes.closedRegion (2*w.L) :=
    Set.prod_mono Ioo_subset_Icc_self (Set.Subset.refl _)
  have hp : HasDerivAt (w.u (0,w.v₀) 1) (w.du (0,w.v₀) 1 w.L) w.L :=
    WallModes.mode_deriv 1 (show w.L ∈ Ioo 0 (2*w.L) from ⟨hL, by linarith⟩)
      ((WallModes.Cylinder.cont hc).mono hsub) (WallModes.Cylinder.cont_x hc)
      (WallModes.Cylinder.deriv_x hc)
  exact hp.unique (hz.congr_of_eventuallyEq hm)

/-- No global Helmholtz extension of the incident field is needed. -/
theorem data_of_local (hL : 0 < w.L) (hq : 4 ≤ w.s)
    {p : Space × V} {z : StripEndpoint} {K D : Set ℂ}
    (hc : ContinuousOn (w.total p) K)
    (hk : ∀ x ∈ Icc 0 (2*w.L), ∀ t, WallSolution.point w.L w.a w.s p.1 x t ∈ K)
    (hf : Helmholtz 1 (w.total p) D) (hd : IsOpen D)
    (hpos : ∀ x ∈ Ioc 0 (2*w.L), ∀ t, WallSolution.point w.L w.a w.s p.1 x t ∈ D)
    (hi : ∀ t, w.total p (w.inner p.1 t) = 0)
    (hz : StripPacked.endpoint w.s z = fun n => w.u p n (2*w.L)) :
    w.Data p z := by
  refine ⟨WarpPullback.cylinder w.a hL.le hq p.1 hc hk hf hd
    (fun x hx => hpos x ⟨hx.1,hx.2.le⟩), ?_, ?_, hz⟩
  · exact fun t => (w.inner_value hL hq p t).trans (hi t)
  · exact WarpPullback.Ux_collar w.a (WarpCylinder.coeff_shapeData hL.le w.s p.1)
      hq hf hd hL.le (fun x hx => hpos x ⟨hL.trans_le hx.1,hx.2⟩)

/-- Local input encoding with zero base density supplies the entire collar. -/
theorem baseCollar_eval (W : WallProblem RegularInput.V) {D : ℝ}
    (hD : W.b < D)
    (hJ : W.J W.v₀ = RegularInput.evaluate D (RegularInput.base D))
    (hσ : W.σ 0 W.v₀ = 0) : W.BaseCollar := by
  refine ⟨D, hD, fun X _ hx => ?_⟩
  change W.J W.v₀ X + W.σ 0 W.v₀ X = _
  rw [hJ, hσ, RegularInput.evaluate_base hx, Pi.zero_apply, add_zero]

/-- These are the terminal observations of the incident field plus both
layers. No interior analyticity is needed. -/
def OuterData : Prop :=
  ∃ z : Space × V → StripEndpoint, AnalyticAt ℝ z (0,w.v₀) ∧
    (∀ᶠ p in 𝓝 ((0 : Space),w.v₀), StripPacked.endpoint w.s (z p) =
      fun n => w.u p n (2*w.L)) ∧
    ∀ n, AnalyticAt ℝ (fun p => w.du p n (2*w.L)) (0,w.v₀)

def LocalCylinder : Prop :=
  ∀ᶠ p in 𝓝 ((0 : Space),w.v₀), w.Cylinder p ∧
    ContinuousOn (Function.uncurry (w.Ux p)) (Icc w.L (2*w.L) ×ˢ univ) ∧
    ∀ t, w.total p (w.inner p.1 t) = 0

theorem residual_laws_bessel {C : ℝ} {R : ℕ → ℂ} (h : Transfer w.L w.b C R)
    (ha : 0 < w.a) (hab : w.a < w.b) (hb : w.a * Real.exp w.L = w.b)
    (hq : 4 ≤ w.s) (hj : besselJ1 w.b = 0) (hb₀ : w.BaseCollar)
    (hc : w.LocalCylinder) (hr : w.OuterData)
    (hdir : WallSolution.PhysicalDirections w.L w.b C (deriv besselJ1 w.b) R w.s w.u w.v₀) :
    w.ResidualLaws h.gap (deriv besselJ1 w.b) C R := by
  unfold LocalCylinder at hc
  obtain ⟨z,hz,he,hs⟩ := hr
  have hd := besselJ1_simple (ha.trans hab) hj
  refine w.residual_laws h hb hq hd hz hs ?_
    (w.base_outer_trace ha hab h.gap hb hq hb₀ hj) ?_ hdir
  · filter_upwards [hc,he] with p hp hp'
    exact ⟨hp.1,fun t => (w.inner_value h.gap hq p t).trans (hp.2.2 t),hp.2.1,hp'⟩
  · rw [w.base_slope ha hab h.gap hb hq hb₀ hc.self_of_nhds.1,
      Complex.ofReal_re]
    exact mul_ne_zero (ha.trans hab).ne' hd

/-- The original physical-reduction inputs after the two permitted radius
reductions, with the Bessel values and projection nondegeneracy discharged. -/
theorem withResidual_bessel {C : ℝ} {R : ℕ → ℂ} (h : Transfer w.L w.b C R)
    (hp : w.PhysicalLaws) (hb : w.a * Real.exp w.L = w.b)
    (hq : 4 ≤ w.s) (hj : besselJ1 w.b = 0) (hb₀ : w.BaseCollar)
    (hc : w.LocalCylinder) (hr : w.OuterData)
    (hdir : WallSolution.PhysicalDirections w.L w.b C (deriv besselJ1 w.b) R w.s w.u w.v₀) :
    ∃ rg rv, rg ≤ w.gRadius ∧ rv ≤ w.vRadius ∧
      let W := w.withResidual h.gap (deriv besselJ1 w.b) rg rv
      W.LocalLaws ∧ AnalyticAt ℝ W.Φ (0,W.v₀) ∧ W.Φ (0,W.v₀) = 0 ∧
        DirectionalFormula W.L W.b C R (weight W.s) W.Φ W.v₀ :=
  w.withResidual_bundle hp (w.residual_laws_bessel h hp.a_pos hp.ab hb hq hj hb₀ hc hr hdir)

end FPW.WallProblem
