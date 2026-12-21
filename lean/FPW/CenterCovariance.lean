import FPW.CenterRotation
import FPW.ArrayCoupling
import FPW.WallProblemPhi

/-!
# Uniqueness of the rotated physical density

A continuous perturbation of the circular layer operator is injective
for small shapes. The trace is a Haar class, but the physical field
comparison and the resulting covariance are pointwise.
-/

noncomputable section
namespace FPW.CenterRotation

open Set Filter MeasureTheory ModeBanach CircleSelf Metric
open scoped Real Topology

local instance : Fact (0 < (2 : ℝ) * π) := ⟨by positivity⟩

variable {L : ℝ} {s : ℕ} {hL : 0 ≤ L} {hs : 4 ≤ s} {R : ℝ} {u : Space}

def InnerUnique (hL : 0 ≤ L) (hs : 4 ≤ s) (u : Space) : Prop :=
  ∀ f g : LogCircleL2,
    (∀ t : ℝ, scatter hL hs u f (recoveredWall besselJ1First (ev L 0 s) u t) =
      scatter hL hs u g (recoveredWall besselJ1First (ev L 0 s) u t)) → f = g

theorem eventually_unique_of_trace (hL : 0 ≤ L) (hs : 4 ≤ s)
    {A : Space → LogCircleL2 →L[ℂ] Trace}
    (hinj : ∀ᶠ u in 𝓝 (0 : Space), Function.Injective (A u))
    (θ : LogTheta → ℝ)
    (ha : ∀ᶠ u in 𝓝 (0 : Space), ∀ f : LogCircleL2, trace (A u f) =ᵐ[logCircleMeasure]
      fun t => scatter hL hs u f (recoveredWall besselJ1First (ev L 0 s) u (θ t))) :
    ∀ᶠ u in 𝓝 (0 : Space), InnerUnique hL hs u := by
  filter_upwards [hinj, ha] with u hu ha' f g he
  apply hu
  apply CircleSelf.trace_ext
  filter_upwards [ha' f, ha' g] with t hf hg
  exact hf.trans ((he (θ t)).trans hg.symm)

theorem InnerUnique.density (h : InnerUnique hL hs u)
    {v : RegularInput.V} {f g : LogCircleL2}
    (hf : InnerZero hL hs R u v f) (hg : InnerZero hL hs R u v g) : f = g := by
  apply h
  intro t
  exact add_left_cancel ((hf t).trans (hg t).symm)

theorem density_rotate (α : ℝ) (h : InnerUnique hL hs (rotate α u))
    {v : RegularInput.V} {f f' : LogCircleL2}
    (hf : InnerZero hL hs R u v f)
    (hf' : InnerZero hL hs R (rotate α u) (RegularInput.rotation α v) f') :
    f' = shift α f :=
  h.density hf' (hf.rotate α)

theorem solved_field_rotate (α : ℝ) (h : InnerUnique hL hs (rotate α u))
    {v : RegularInput.V} {f f' : LogCircleL2}
    (hf : InnerZero hL hs R u v f)
    (hf' : InnerZero hL hs R (rotate α u) (RegularInput.rotation α v) f') (x : ℂ) :
    field hL hs R (rotate α u) (RegularInput.rotation α v) f' (wallPhase α * x) =
      wallPhase α * field hL hs R u v f x := by
  rw [density_rotate α h hf hf', field_rotate]

theorem solved_outer_zero (α b : ℝ) (h : InnerUnique hL hs (rotate α u))
    {v : RegularInput.V} {f f' : LogCircleL2}
    (hf : InnerZero hL hs R u v f)
    (hf' : InnerZero hL hs R (rotate α u) (RegularInput.rotation α v) f')
    (hz : ∀ t : ℝ, field hL hs R u v f (recoveredWall b (ev L L s) u t) = 0) :
    ∀ t : ℝ, field hL hs R (rotate α u) (RegularInput.rotation α v) f'
      (recoveredWall b (ev L L s) (rotate α u) t) = 0 := by
  intro t
  rw [density_rotate α h hf hf',
    field_rotate_wall hL hs R α b (show L ∈ Icc 0 (2*L) from ⟨hL, by linarith⟩),
    hz, mul_zero]

abbrev LayerOp := LogCircleL2 →L[ℂ] Trace
abbrev Solver := Trace →L[ℂ] LogCircleL2
abbrev Reader := RegularInput.V →L[ℂ] Trace

/-- Identification of the actual Dirichlet operator, valid on Haar classes. -/
def RealizesLayer (hL : 0 ≤ L) (hs : 4 ≤ s) (u : Space) (A : LayerOp) : Prop :=
  ∀ f : LogCircleL2, trace (A f) =ᵐ[logCircleMeasure]
    fun t => scatter hL hs u f (IncidentWallBasis.y besselJ1First hL hs u t)

def RealizesIncident (hL : 0 ≤ L) (hs : 4 ≤ s) (R : ℝ) (u : Space) (Q : Reader) : Prop :=
  ∀ v : RegularInput.V, trace (Q v) =ᵐ[logCircleMeasure]
    fun t => RegularInput.evaluate R v (IncidentWallBasis.y besselJ1First hL hs u t)

theorem trace_negative (q : Trace) :
    trace (-q) =ᵐ[logCircleMeasure] fun t => -trace q t := by
  have h := CrossDisk.trace_add_ae q (-q)
  rw [add_neg_cancel] at h
  filter_upwards [h, Lp.coeFn_zero ℂ 2 logCircleMeasure] with t ht hz
  apply eq_neg_of_add_eq_zero_right
  rw [← ht]
  change (0 : ℂ) + (0 : LogCircleL2) t = 0
  rw [hz, Pi.zero_apply, add_zero]

theorem inner_zero_ae_iff {A : LayerOp} {Q : Reader}
    (hA : RealizesLayer hL hs u A) (hQ : RealizesIncident hL hs R u Q)
    (v : RegularInput.V) (f : LogCircleL2) :
    A f = -Q v ↔ ∀ᵐ t ∂logCircleMeasure,
      field hL hs R u v f (IncidentWallBasis.y besselJ1First hL hs u t) = 0 := by
  constructor
  · intro h
    have ht := hA f
    rw [h] at ht
    filter_upwards [ht, hQ v, trace_negative (Q v)] with t hk hi hn
    rw [field, Pi.add_apply, ← hk, hn, hi, add_neg_cancel]
  · intro h
    apply CircleSelf.trace_ext
    filter_upwards [hA f, hQ v, trace_negative (Q v), h] with t hk hi hn hz
    rw [hk, hn, hi]
    rw [field, Pi.add_apply] at hz
    exact eq_neg_of_add_eq_zero_right hz

theorem inner_zero_ae_rotate (α : ℝ) {v : RegularInput.V} {f : LogCircleL2}
    (h : ∀ᵐ t ∂logCircleMeasure,
      field hL hs R u v f (IncidentWallBasis.y besselJ1First hL hs u t) = 0) :
    ∀ᵐ t ∂logCircleMeasure,
      field hL hs R (rotate α u) (RegularInput.rotation α v) (shift α f)
        (IncidentWallBasis.y besselJ1First hL hs (rotate α u) t) = 0 := by
  have hm := (measurePreserving_sub_right logCircleMeasure
    (α : LogTheta)).quasiMeasurePreserving.ae h
  filter_upwards [hm] with t ht
  have hw := source_rotate besselJ1First hL hs α u (t - (α : LogTheta))
  rw [sub_add_cancel] at hw
  rw [hw, field_rotate, ht, mul_zero]

/-- The true solution density intertwines with rotation. The boundary
comparisons here only involve a.e. representatives and normalized Haar
measure. Uniformity in all angles comes from the shape isometry. -/
theorem eventually_density_rotate (hL : 0 ≤ L) (hs : 4 ≤ s) (R : ℝ)
    {A : Space → LayerOp} {S : Space → Solver} {Q : Space → Reader}
    (ha : ∀ᶠ g in 𝓝 (0 : Space), RealizesLayer hL hs g (A g))
    (hq : ∀ᶠ g in 𝓝 (0 : Space), RealizesIncident hL hs R g (Q g))
    (he : ∀ᶠ g in 𝓝 (0 : Space), ∀ q f, A g f = -q ↔ f = S g q) :
    ∀ᶠ g in 𝓝 (0 : Space), ∀ (α : ℝ) (v : RegularInput.V),
      S (rotate α g) (Q (rotate α g) (RegularInput.rotation α v)) =
        shift α (S g (Q g v)) := by
  have hall := ha.and (hq.and he)
  filter_upwards [hall, eventually_forall_rotate hall] with g hg hg' α v
  obtain ⟨hA, hQ, hE⟩ := hg
  obtain ⟨hA', hQ', hE'⟩ := hg' α
  have hzero := (inner_zero_ae_iff hA hQ v _).mp ((hE (Q g v) _).mpr rfl)
  exact ((hE' _ _).mp ((inner_zero_ae_iff hA' hQ' _ _).mpr
    (inner_zero_ae_rotate α hzero))).symm

/-- Physical scattering, pointwise everywhere, including on both walls. -/
theorem eventually_scatter_rotate (hL : 0 ≤ L) (hs : 4 ≤ s) (R : ℝ)
    {A : Space → LayerOp} {S : Space → Solver} {Q : Space → Reader}
    (ha : ∀ᶠ g in 𝓝 (0 : Space), RealizesLayer hL hs g (A g))
    (hq : ∀ᶠ g in 𝓝 (0 : Space), RealizesIncident hL hs R g (Q g))
    (he : ∀ᶠ g in 𝓝 (0 : Space), ∀ q f, A g f = -q ↔ f = S g q) :
    ∀ᶠ g in 𝓝 (0 : Space), ∀ (α : ℝ) (v : RegularInput.V) (x : ℂ),
      scatter hL hs (rotate α g)
        (S (rotate α g) (Q (rotate α g) (RegularInput.rotation α v))) (wallPhase α * x) =
      wallPhase α * scatter hL hs g (S g (Q g v)) x := by
  filter_upwards [eventually_density_rotate hL hs R ha hq he] with g hg α v x
  rw [hg, scatter_rotate]

variable {w : WallProblem RegularInput.V}

/-- Physical pointwise covariance is the only rotation assertion needed
by the projected zero test. -/
def CovariantAt (w : WallProblem RegularInput.V) (g : Space) : Prop :=
  ∀ (α : ℝ) (v : RegularInput.V) (x : ℂ),
    w.σ (rotate α g) (w.rot α v) (wallPhase α * x) = wallPhase α * w.σ g v x

theorem total_rotate (hc : RegularInput.Coordinates w)
    (h : CovariantAt w u) (α : ℝ) (v : RegularInput.V) (x : ℂ) :
    w.total (rotate α u, w.rot α v) (wallPhase α * x) =
      wallPhase α * w.total (u, v) x := by
  change w.J (w.rot α v) (wallPhase α * x) + w.σ (rotate α u) (w.rot α v) (wallPhase α * x) =
    wallPhase α * (w.J v x + w.σ u v x)
  rw [h, hc.incident, hc.orbit, mul_add]
  exact congrArg (· + wallPhase α * w.σ u v x) (evaluate_rotate (4*w.A) α v x)

theorem middle_zero (hc : RegularInput.Coordinates w) (hL : 0 ≤ w.L) (hs : 3 ≤ w.s)
    (h : CovariantAt w u) (α : ℝ) (v : RegularInput.V)
    (hz : ∀ t, w.total (u, v) (w.outer u t) = 0) :
    ∀ t, w.total (rotate α u, w.rot α v) (w.outer (rotate α u) t) = 0 := by
  intro t
  rw [outer_rotate w hL hs, total_rotate hc h, hz, mul_zero]

theorem physical_cov (hc : RegularInput.Coordinates w) (hL : 0 ≤ w.L) (hs : 3 ≤ w.s)
    (h : ∀ g ∈ closedBall (0 : Space) w.gRadius, CovariantAt w g) :
    ∀ v ∈ ball w.v₀ w.vRadius, ∀ᶠ α in 𝓝 (0 : ℝ),
      w.rot α v ∈ ball w.v₀ w.vRadius →
      ∀ g ∈ closedBall (0 : Space) w.gRadius,
        (∀ t, w.total (g, v) (w.outer g t) = 0) →
        ∀ t, w.total (rotate α g, w.rot α v) (w.outer (rotate α g) t) = 0 := by
  intro v _
  exact Eventually.of_forall fun α _ g hg => middle_zero hc hL hs (h g hg) α v

theorem physical_laws (hc : RegularInput.Coordinates w)
    (ha : 0 < w.a) (hab : w.a < w.b) (hb : w.b ≤ w.A) (hL : 0 ≤ w.L)
    (hs : 3 ≤ w.s) (hg : 0 < w.gRadius) (hv : 0 < w.vRadius)
    (h : ∀ g ∈ closedBall (0 : Space) w.gRadius, CovariantAt w g)
    (hrad : ∀ g ∈ closedBall (0 : Space) w.gRadius, ∀ v ∈ ball w.v₀ w.vRadius,
      ∀ H, Jordan H → frontier H = range (w.inner g) → ∃ F, Radiator 1 H (w.σ g v) F) :
    w.PhysicalLaws := by
  refine ⟨ha, hab, hb, hs, hg, hv, ?_, ?_, ?_, physical_cov hc hL hs h, hrad⟩
  · intro v
    rw [hc.orbit]
    exact RegularInput.rotation_zero v
  · intro α
    rw [hc.orbit, hc.base_input]
    exact rotation_fix _ _
  · intro α v
    rw [hc.orbit]
    exact rotation_norm α v

end FPW.CenterRotation
