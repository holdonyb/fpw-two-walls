import FPW.Realization
import FPW.WarpPullback
import FPW.WallModesODE

/-!
# The physical projected map in a WallProblem

All coefficients are computed from the incident field and the actual
scattered field on the real cylinder. The analytic mixed inverse is used
to identify this map near the base. Its arbitrary extension away from
weighted data is never used in the physical conclusions.
-/

noncomputable section

namespace FPW.WallProblem

open Filter Set Metric Topology ModeBanach
open WallSolution WallProjection

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable (w : WallProblem V)

def total (p : Space × V) (X : ℂ) : ℂ := w.J p.2 X + w.σ p.1 p.2 X

def U (p : Space × V) :=
  WarpPullback.U w.a (WarpCylinder.coeff w.L w.s p.1) (w.total p)

def Ux (p : Space × V) :=
  WarpPullback.Ux w.a (WarpCylinder.coeff w.L w.s p.1) (w.total p)

def u (p : Space × V) := WallModes.mode (w.U p)

def du (p : Space × V) := WallModes.mode (w.Ux p)

/-- Only a local Helmholtz field around the strip is needed. -/
def Cylinder (p : Space × V) : Prop :=
  let g := WarpCylinder.coeff w.L w.s p.1
  WallModes.Cylinder w.L w.a w.s p.1 (w.U p) (w.Ux p)
    (WarpPullback.Uxx w.a g (w.total p)) (WarpPullback.Ut w.a g (w.total p))
    (WarpPullback.Utt w.a g (w.total p))

structure Data (p : Space × V) (z : StripEndpoint) : Prop where
  cylinder : w.Cylinder p
  inner : ∀ t, w.U p 0 t = 0
  collar : ContinuousOn (Function.uncurry (w.Ux p)) (Icc w.L (2*w.L) ×ˢ univ)
  endpoint : StripPacked.endpoint w.s z = fun n => w.u p n (2*w.L)

/-- A continuous representative at the physical middle curve. -/
theorem outer_value (hL : 0 < w.L) (hb : w.a * Real.exp w.L = w.b)
    (hq : 4 ≤ w.s) (p : Space × V) (t : ℝ) :
    w.U p w.L t = w.total p (w.outer p.1 t) := by
  rw [U, WarpPullback.U, WarpPullback.pos, WarpCylinder.P_outer w.a w.b hL.le hb _ hq]
  rfl

theorem inner_value (hL : 0 < w.L) (hq : 4 ≤ w.s) (p : Space × V) (t : ℝ) :
    w.U p 0 t = w.total p (w.inner p.1 t) := by
  rw [U, WarpPullback.U, WarpPullback.pos, WarpCylinder.P_inner w.a hL.le _ hq]
  rfl

theorem outer_zero_iff (hL : 0 < w.L) (hb : w.a * Real.exp w.L = w.b)
    (hq : 4 ≤ w.s) {p : Space × V} (hc : w.Cylinder p) :
    (∀ j, w.u p j w.L = 0) ↔ ∀ t, w.total p (w.outer p.1 t) = 0 := by
  have hx : w.L ∈ Icc 0 (2*w.L) := ⟨hL.le, by linarith⟩
  have hz := (WallModes.Cylinder.trace hc hx (F := w.total p) (fun _ => rfl)).zero_iff
  refine hz.trans ?_
  have he (t : ℝ) : WallSolution.point w.L w.a w.s p.1 w.L t = w.outer p.1 t :=
    WarpCylinder.P_outer w.a w.b hL.le hb _ hq t
  simp only [he]

/-- Canonical packing when the physical coefficients are weighted. -/
def packed (hL : 0 < w.L) (p : Space × V) : StripPacked (2*w.L) := by
  classical
  exact if h : stripB (2*w.L) w.s (w.u p) then StripPacked.pack (length_pos hL) h else 0

def residual (hL : 0 < w.L) (d : ℝ) : Space × V → Space :=
  equation hL w.s d (w.packed hL)

theorem packed_eq (hL : 0 < w.L) {p : Space × V} {A : StripPacked (2*w.L)}
    (hm : Matches w.L w.a w.s p.1 A (w.u p) (w.du p)) : w.packed hL p = A := by
  classical
  have h := hm.mem hL
  unfold packed
  rw [dif_pos h]
  apply StripPacked.raw_ext w.s
  intro n x hx
  exact (StripPacked.raw_pack _ h n hx).trans (hm.readout n hx).symm

/-- The analytic inverse is pinned down by matching on the physical open
cylinder rather than being an additional assumption about the field map. -/
theorem packed_analyticAt (hL : 0 < w.L) (hq : 4 ≤ w.s)
    {z : Space × V → StripEndpoint}
    (hz : AnalyticAt ℝ z (0,w.v₀))
    (hslope : ∀ n, AnalyticAt ℝ (fun p => w.du p n (2*w.L)) (0,w.v₀))
    (hdata : ∀ᶠ p in 𝓝 ((0 : Space),w.v₀), w.Data p (z p)) :
    AnalyticAt ℝ (w.packed hL) (0,w.v₀) ∧
    ∀ᶠ p in 𝓝 ((0 : Space),w.v₀),
      Matches w.L w.a w.s p.1 (w.packed hL p) (w.u p) (w.du p) := by
  let s := w.s - 1
  have hs : 1 ≤ s := by unfold s; omega
  have he : s+1 = w.s := Nat.sub_add_cancel (by omega)
  obtain ⟨W⟩ := window_exists hL hs w.a
  have ht : ∀ᶠ p in 𝓝 ((0 : Space),w.v₀),
      Terminal w.L w.a (s+1) W.K p.1 (z p) (w.u p) (w.du p) := by
    rw [he]
    filter_upwards [hdata] with p hp
    exact WallModes.Cylinder.terminal hp.cylinder hL hq hp.inner
      (by linarith : w.L < 2*w.L) hp.collar hp.endpoint W.K
  let A := W.field z w.du
  have ha : AnalyticAt ℝ A (0,w.v₀) := W.field_analyticAt hz (fun n _ => hslope n)
  have hm : ∀ᶠ p in 𝓝 ((0 : Space),w.v₀),
      Matches w.L w.a w.s p.1 (A p) (w.u p) (w.du p) := by
    have H := W.matches ht
    change ∀ᶠ p in 𝓝 ((0 : Space),w.v₀),
      Matches w.L w.a (s+1) p.1 (A p) (w.u p) (w.du p) at H
    exact he ▸ H
  refine ⟨ha.congr (hm.mono (fun _ hp => (w.packed_eq hL hp).symm)), ?_⟩
  filter_upwards [hm] with p hp
  rw [w.packed_eq hL hp]
  exact hp

private theorem nondegenerate_near {L a d : ℝ} {q : ℕ} {v₀ : V}
    {A : Space × V → StripPacked (2*L)} {u du : Space × V → ℤ → ℝ → ℂ}
    (hL : 0 < L) (hq : 4 ≤ q) (hd : d ≠ 0)
    (ha : AnalyticAt ℝ A (0,v₀))
    (hm : ∀ᶠ p in 𝓝 ((0 : Space),v₀), Matches L a q p.1 (A p) (u p) (du p))
    (hne : (du (0,v₀) 1 L).re ≠ 0) :
    ∀ᶠ p in 𝓝 ((0 : Space),v₀),
      traceMap hL q d (A p) = 0 ↔ ∀ n, u p n L = 0 := by
  cases q with
  | zero => omega
  | succ s =>
    have hs : 1 ≤ s := by omega
    filter_upwards [hm, velocity_near hL hs ha hm hne] with p hp hv
    exact hp.trace_iff hL hs hd hv

/-- The exact four local conclusions used downstream. -/
structure ResidualLaws (hL : 0 < w.L) (d C : ℝ) (R : ℕ → ℂ) : Prop where
  analytic : AnalyticAt ℝ (w.residual hL d) (0,w.v₀)
  base : w.residual hL d (0,w.v₀) = 0
  directions : DirectionalFormula w.L w.b C R (weight w.s) (w.residual hL d) w.v₀
  traces : ∀ᶠ p in 𝓝 ((0 : Space),w.v₀),
    (∀ t, w.total p (w.inner p.1 t) = 0) ∧
    (w.residual hL d p = 0 ↔ ∀ t, w.total p (w.outer p.1 t) = 0)

/-- The projected problem follows from the outer observations, the ordinary
cylinder equation and physical first variations. The derivative at each
perturbation is recovered from the integral identity and never assumed. -/
theorem residual_laws {C d : ℝ} {R : ℕ → ℂ} (h : Transfer w.L w.b C R)
    (hb : w.a * Real.exp w.L = w.b) (hq : 4 ≤ w.s) (hd : d ≠ 0)
    {z : Space × V → StripEndpoint}
    (hz : AnalyticAt ℝ z (0,w.v₀))
    (hslope : ∀ n, AnalyticAt ℝ (fun p => w.du p n (2*w.L)) (0,w.v₀))
    (hdata : ∀ᶠ p in 𝓝 ((0 : Space),w.v₀), w.Data p (z p))
    (hbase : ∀ t, w.total (0,w.v₀) (w.outer 0 t) = 0)
    (hne : (w.du (0,w.v₀) 1 w.L).re ≠ 0)
    (hdir : PhysicalDirections w.L w.b C d R w.s w.u w.v₀) :
    w.ResidualLaws h.gap d C R := by
  obtain ⟨ha, hm⟩ := w.packed_analyticAt h.gap hq hz hslope hdata
  have ht := nondegenerate_near h.gap hq hd ha hm hne
  refine ⟨equation_analyticAt h.gap w.s d ha, ?_,
    equation_directions h (physical_directions h.gap hm hdir), ?_⟩
  · exact ht.self_of_nhds.mpr
      ((w.outer_zero_iff h.gap hb hq hdata.self_of_nhds.cylinder).mpr hbase)
  · filter_upwards [ht, hdata] with p hp hD
    exact ⟨fun t => (w.inner_value h.gap hq p t).symm.trans (hD.inner t),
      hp.trans (w.outer_zero_iff h.gap hb hq hD.cylinder)⟩

/-- Keep the radii of the nominal problem as upper bounds. -/
def withResidual (hL : 0 < w.L) (d rg rv : ℝ) : WallProblem V :=
  { w with Φ := w.residual hL d, gRadius := rg, vRadius := rv }

/-- The physical transfer assumptions that do not concern the projection.
The rotated solution need only be treated while both incident fields belong
to the same open ball. -/
structure PhysicalLaws : Prop where
  a_pos : 0 < w.a
  ab : w.a < w.b
  bA : w.b ≤ w.A
  regularity : 3 ≤ w.s
  g_pos : 0 < w.gRadius
  v_pos : 0 < w.vRadius
  rot_zero : ∀ v, w.rot 0 v = v
  rot_base : ∀ α, w.rot α w.v₀ = w.v₀
  rot_norm : ∀ α v, ‖w.rot α v‖ = ‖v‖
  cov : ∀ v ∈ ball w.v₀ w.vRadius, ∀ᶠ α in 𝓝 (0 : ℝ),
    w.rot α v ∈ ball w.v₀ w.vRadius →
    ∀ g ∈ closedBall (0 : Space) w.gRadius,
      (∀ t, w.total (g,v) (w.outer g t) = 0) →
      ∀ t, w.total (rotate α g,w.rot α v) (w.outer (rotate α g) t) = 0
  radiation : ∀ g ∈ closedBall (0 : Space) w.gRadius, ∀ v ∈ ball w.v₀ w.vRadius,
    ∀ H, Jordan H → frontier H = range (w.inner g) → ∃ F, Radiator 1 H (w.σ g v) F

/-- Shrinking preserves all geometry, incident, rotation and radiation maps.
It ensures that the true zero test applies also on the closed shape ball. -/
theorem withResidual_local {hL : 0 < w.L} {d C : ℝ} {R : ℕ → ℂ}
    (hp : w.PhysicalLaws) (hr : w.ResidualLaws hL d C R) :
    ∃ rg rv, rg ≤ w.gRadius ∧ rv ≤ w.vRadius ∧ (w.withResidual hL d rg rv).LocalLaws := by
  obtain ⟨ε,hε,he⟩ := nhds_basis_closedBall.eventually_iff.mp hr.traces
  let rg := min ε w.gRadius
  let rv := min ε w.vRadius
  have hrg : 0 < rg := lt_min hε hp.g_pos
  have hrv : 0 < rv := lt_min hε hp.v_pos
  have h1 : closedBall (0 : Space) rg ⊆ closedBall 0 w.gRadius :=
    closedBall_subset_closedBall (min_le_right _ _)
  have h2 : ball w.v₀ rv ⊆ ball w.v₀ w.vRadius := ball_subset_ball (min_le_right _ _)
  have hmem {g : Space} {v : V} (hg : g ∈ closedBall 0 rg) (hv : v ∈ ball w.v₀ rv) :
      (g,v) ∈ closedBall ((0 : Space),w.v₀) ε := by
    rw [mem_closedBall, Prod.dist_eq]
    exact max_le ((mem_closedBall.mp hg).trans (min_le_left _ _))
      ((mem_ball.mp hv).le.trans (min_le_left _ _))
  refine ⟨rg, rv, min_le_right _ _, min_le_right _ _,
    hp.a_pos, hp.ab, hp.bA, hL, hp.regularity, hrg, hrv, hp.rot_zero, ?_, ?_, ?_, ?_⟩
  · intro v hv
    filter_upwards [hp.cov v (h2 hv)] with α hcov
    have hv' : w.rot α v ∈ ball w.v₀ rv := by
      rw [mem_ball, dist_eq_norm, ← hp.rot_base α, ← map_sub, hp.rot_norm, ← dist_eq_norm]
      exact hv
    intro g hg hg0
    have hg' : rotate α g ∈ closedBall (0 : Space) rg := by
      rw [mem_closedBall, dist_zero_right, rotate_norm, ← dist_zero_right]
      exact mem_closedBall.mp hg
    exact (he (hmem hg' hv')).2.mpr
      (hcov (h2 hv') g (h1 hg) ((he (hmem hg hv)).2.mp hg0))
  · exact fun _ hg _ hv => (he (hmem hg hv)).1
  · exact fun _ hg _ hv => (he (hmem hg hv)).2.mp
  · exact fun g hg v hv => hp.radiation g (h1 hg) v (h2 hv)

/-- Inputs to the existing physical reduction theorem. -/
theorem withResidual_bundle {hL : 0 < w.L} {d C : ℝ} {R : ℕ → ℂ}
    (hp : w.PhysicalLaws) (hr : w.ResidualLaws hL d C R) :
    ∃ rg rv, rg ≤ w.gRadius ∧ rv ≤ w.vRadius ∧
      let W := w.withResidual hL d rg rv
      W.LocalLaws ∧ AnalyticAt ℝ W.Φ (0,W.v₀) ∧ W.Φ (0,W.v₀) = 0 ∧
        DirectionalFormula W.L W.b C R (weight W.s) W.Φ W.v₀ := by
  obtain ⟨rg, rv, hg, hv, hl⟩ := w.withResidual_local hp hr
  exact ⟨rg,rv,hg,hv,hl,hr.analytic,hr.base,hr.directions⟩

end FPW.WallProblem
