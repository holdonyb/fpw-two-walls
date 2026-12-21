import FPW.DeformedRadiator
import FPW.WallDiagonal
import FPW.RegularWave

/-!
# Rotating the two physical source layers

The angular translation and scalar phase act on the Haar L² classes.
Their action is diagonal on all signed modes, so it commutes with both
source projections. The same action is used on the receiver and on the
regular incident field.
-/

noncomputable section
namespace FPW.CenterRotation

open Set Filter MeasureTheory AddCircle ModeBanach CircleSelf
open scoped Real Topology ENNReal

local instance : Fact (0 < (2 : ℝ) * π) := ⟨by positivity⟩


/-- Simultaneous angular translation and scalar phase in physical coordinates. -/
def shift (α : ℝ) (f : LogCircleL2) : LogCircleL2 :=
  wallPhase α • Lp.compMeasurePreserving _ (measurePreserving_sub_right logCircleMeasure
    (α : LogTheta)) f

theorem shift_ae (α : ℝ) (f : LogCircleL2) :
    (shift α f : LogTheta → ℂ) =ᵐ[logCircleMeasure]
      fun t => wallPhase α * f (t - (α : LogTheta)) := by
  refine (Lp.coeFn_smul _ _).trans ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving f
    (measurePreserving_sub_right logCircleMeasure (α : LogTheta))] with t ht
  rw [Pi.smul_apply, ht]
  rfl

theorem shift_norm (α : ℝ) (f : LogCircleL2) : ‖shift α f‖ = ‖f‖ := by
  rw [shift, norm_smul, Lp.norm_compMeasurePreserving, wallPhase,
    Complex.norm_exp_ofReal_mul_I, one_mul]

theorem shift_coeff (α : ℝ) (f : LogCircleL2) (n : ℤ) :
    fourierCoeff (shift α f) n =
      (wallPhase α * fourier (-n) (α : LogTheta)) * fourierCoeff f n := by
  rw [fourierCoeff_congr_ae (shift_ae α f)]
  unfold fourierCoeff
  rw [← integral_const_mul, ← integral_add_right_eq_self (μ := logCircleMeasure)
    (fun t => fourier (-n) t • (wallPhase α * f (t - (α : LogTheta)))) (α : LogTheta)]
  apply integral_congr_ae
  filter_upwards with t
  have he : fourier (-n) (t + (α : LogTheta)) =
      fourier (-n) t * fourier (-n) (α : LogTheta) := by
    rw [fourier_apply, fourier_apply, fourier_apply, smul_add, toCircle_add, Circle.coe_mul]
  rw [add_sub_cancel_right, he, smul_eq_mul, smul_eq_mul]
  ring

private theorem lp_ext {f g : LogCircleL2} (h : ∀ n : ℤ, fourierCoeff f n = fourierCoeff g n) :
    f = g := by
  apply (@fourierBasis (2 * π) _).repr.injective
  ext n
  rw [fourierBasis_repr, fourierBasis_repr]
  exact h n

theorem shift_inner (α : ℝ) (f : LogCircleL2) :
    WallDiagonal.inner (shift α f) = shift α (WallDiagonal.inner f) := by
  apply lp_ext
  intro n
  rw [WallDiagonal.inner_coeff, shift_coeff, shift_coeff, WallDiagonal.inner_coeff]
  split <;> simp

theorem shift_outer (α : ℝ) (f : LogCircleL2) :
    WallDiagonal.outer (shift α f) = shift α (WallDiagonal.outer f) := by
  apply lp_ext
  intro n
  rw [WallDiagonal.outer_coeff, shift_coeff, shift_coeff, WallDiagonal.outer_coeff]
  split <;> simp

theorem phase_add (α θ : ℝ) : wallPhase (θ + α) = wallPhase α * wallPhase θ := by
  change oscExp (θ + α) = oscExp α * oscExp θ
  rw [add_comm, oscExp_add]

theorem wall_rotate {x L : ℝ} {s : ℕ} (a : ℝ) (hx : x ∈ Icc 0 (2*L))
    (hs : 3 ≤ s) (α θ : ℝ) (u : Space) :
    recoveredWall a (ev L x s) (rotate α u) (θ + α) =
      wallPhase α * recoveredWall a (ev L x s) u θ := by
  rw [recoveredWall, recoveredWall, ev_shift hx hs, add_sub_cancel_right, phase_add]
  ring

theorem source_rotate {L : ℝ} {s : ℕ} (a : ℝ) (hL : 0 ≤ L) (hs : 4 ≤ s)
    (α : ℝ) (u : Space) (t : LogTheta) :
    IncidentWallBasis.y a hL hs (rotate α u) (t + (α : LogTheta)) =
      wallPhase α * IncidentWallBasis.y a hL hs u t := by
  induction t using QuotientAddGroup.induction_on with
  | _ θ =>
    rw [← AddCircle.coe_add, IncidentWallBasis.y_real, IncidentWallBasis.y_real,
      IncidentWallBasis.X_inner a hL hs, IncidentWallBasis.X_inner a hL hs]
    exact wall_rotate a (IncidentWallBasis.inner_mem hL) (by omega : 3 ≤ s) α θ u

theorem disk_rotate (r α : ℝ) (t : LogTheta) :
    diskSource 0 r (t + (α : LogTheta)) = wallPhase α * diskSource 0 r t := by
  induction t using QuotientAddGroup.induction_on with
  | _ θ =>
    rw [← AddCircle.coe_add, diskSource, diskSource, IncidentWallBasis.phase_fourier_one,
      IncidentWallBasis.phase_fourier_one, phase_add]
    ring

/-- The translation in the integration variable is exact for the normalized
Haar measure. No limiting argument near either wall is needed. -/
theorem layer_rotate {y y' : LogTheta → ℂ} (H : ℝ → ℂ) (α : ℝ)
    (hy : ∀ t : LogTheta, y' (t + (α : LogTheta)) = wallPhase α * y t)
    (f : LogCircleL2) (x : ℂ) :
    layerField logCircleMeasure y' (shift α f) H (wallPhase α * x) =
      wallPhase α * layerField logCircleMeasure y f H x := by
  unfold layerField
  have h : (∫ t, shift α f t * H ‖wallPhase α * x - y' t‖ ∂logCircleMeasure) =
      ∫ t, (wallPhase α * f (t - (α : LogTheta))) * H ‖wallPhase α * x - y' t‖
        ∂logCircleMeasure := by
    apply integral_congr_ae
    filter_upwards [shift_ae α f] with t ht
    rw [ht]
  rw [h, ← integral_const_mul, ← integral_add_right_eq_self (μ := logCircleMeasure)
    (fun t => (wallPhase α * f (t - (α : LogTheta))) * H ‖wallPhase α * x - y' t‖)
    (α : LogTheta)]
  apply integral_congr_ae
  filter_upwards with t
  rw [add_sub_cancel_right, hy t, ← mul_sub, norm_mul,
    show ‖wallPhase α‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul, mul_assoc]

theorem two_layers_rotate {L : ℝ} {s : ℕ} (a r : ℝ) (hL : 0 ≤ L) (hs : 4 ≤ s)
    (α : ℝ) (u : Space) (f : LogCircleL2) (x : ℂ) :
    centerTwoLayers (IncidentWallBasis.y a hL hs (rotate α u)) (diskSource 0 r)
      (WallDiagonal.outer (shift α f)) (WallDiagonal.inner (shift α f)) (wallPhase α * x) =
    wallPhase α * centerTwoLayers (IncidentWallBasis.y a hL hs u) (diskSource 0 r)
      (WallDiagonal.outer f) (WallDiagonal.inner f) x := by
  rw [shift_inner, shift_outer, centerTwoLayers, centerTwoLayers, Pi.add_apply, Pi.add_apply,
    layer_rotate _ α (source_rotate a hL hs α u), layer_rotate _ α (disk_rotate r α), mul_add]

theorem evaluate_rotate (R α : ℝ) (v : RegularInput.V) (x : ℂ) :
    RegularInput.evaluate R (RegularInput.rotation α v) (wallPhase α * x) =
      wallPhase α * RegularInput.evaluate R v x := by
  change RegularInput.evaluate R (RegularInput.rotation α v) (oscExp α * x) =
    oscExp α * RegularInput.evaluate R v x
  rw [RegularInput.evaluate_rotation, ← mul_assoc (oscExp (-α)), ← oscExp_add, neg_add_cancel]
  simp only [oscExp, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]

variable {L : ℝ} {s : ℕ}

/-- The physical solution map before specifying the density solver. -/
def scatter (hL : 0 ≤ L) (hs : 4 ≤ s) (u : Space) (f : LogCircleL2) : Field :=
  centerTwoLayers (IncidentWallBasis.y besselJ1First hL hs u)
    (diskSource 0 (besselJ1First / 2)) (WallDiagonal.outer f) (WallDiagonal.inner f)

theorem scatter_rotate (hL : 0 ≤ L) (hs : 4 ≤ s)
    (α : ℝ) (u : Space) (f : LogCircleL2) (x : ℂ) :
    scatter hL hs (rotate α u) (shift α f) (wallPhase α * x) =
      wallPhase α * scatter hL hs u f x :=
  two_layers_rotate _ _ hL hs α u f x

/-- Total field before imposing either boundary condition. -/
def field (hL : 0 ≤ L) (hs : 4 ≤ s) (R : ℝ) (u : Space)
    (v : RegularInput.V) (f : LogCircleL2) : Field :=
  RegularInput.evaluate R v + scatter hL hs u f

theorem field_rotate (hL : 0 ≤ L) (hs : 4 ≤ s) (R α : ℝ)
    (u : Space) (v : RegularInput.V) (f : LogCircleL2) (x : ℂ) :
    field hL hs R (rotate α u) (RegularInput.rotation α v) (shift α f) (wallPhase α * x) =
      wallPhase α * field hL hs R u v f x := by
  rw [field, field, Pi.add_apply, Pi.add_apply, scatter_rotate, evaluate_rotate, mul_add]

theorem field_rotate_wall (hL : 0 ≤ L) (hs : 4 ≤ s) (R α a : ℝ)
    {x : ℝ} (hx : x ∈ Icc 0 (2*L)) (u : Space) (v : RegularInput.V)
    (f : LogCircleL2) (t : ℝ) :
    field hL hs R (rotate α u) (RegularInput.rotation α v) (shift α f)
      (recoveredWall a (ev L x s) (rotate α u) t) =
    wallPhase α * field hL hs R u v f (recoveredWall a (ev L x s) u (t-α)) := by
  have he := wall_rotate a hx (show 3 ≤ s by omega) α (t-α) u
  rw [sub_add_cancel] at he
  rw [he, field_rotate]

/-- Vanishing at the true inner wall, for every real angle. -/
def InnerZero (hL : 0 ≤ L) (hs : 4 ≤ s) (R : ℝ) (u : Space)
    (v : RegularInput.V) (f : LogCircleL2) : Prop :=
  ∀ t : ℝ, field hL hs R u v f (recoveredWall besselJ1First (ev L 0 s) u t) = 0

theorem InnerZero.rotate {hL : 0 ≤ L} {hs : 4 ≤ s} {R : ℝ} {u : Space}
    {v : RegularInput.V} {f : LogCircleL2} (h : InnerZero hL hs R u v f) (α : ℝ) :
    InnerZero hL hs R (ModeBanach.rotate α u) (RegularInput.rotation α v) (shift α f) := by
  intro t
  rw [field_rotate_wall hL hs R α _ (IncidentWallBasis.inner_mem hL), h, mul_zero]

theorem eventually_forall_rotate {P : Space → Prop} (h : ∀ᶠ u in 𝓝 (0 : Space), P u) :
    ∀ᶠ u in 𝓝 (0 : Space), ∀ α : ℝ, P (rotate α u) := by
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds (0 : Space) hr] with u hu α
  apply hs
  rw [Metric.mem_ball, dist_zero_right, rotate_norm]
  simpa only [Metric.mem_ball, dist_zero_right] using hu

theorem outer_rotate (w : WallProblem RegularInput.V) (hL : 0 ≤ w.L)
    (hs : 3 ≤ w.s) (α t : ℝ) (u : Space) :
    w.outer (rotate α u) t = wallPhase α * w.outer u (t-α) := by
  have h := wall_rotate w.b (show w.L ∈ Icc 0 (2*w.L) from ⟨hL, by linarith⟩)
    hs α (t-α) u
  rw [sub_add_cancel] at h
  exact h


theorem rotation_norm (α : ℝ) (v : RegularInput.V) :
    ‖RegularInput.rotation α v‖ = ‖v‖ := by
  have he (n : ℤ) : ‖RegularInput.rotation α v n‖ = ‖v n‖ := by
    rw [RegularInput.rotation_apply, norm_mul, RegularInput.phase_norm, one_mul]
  apply le_antisymm
  · apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
    intro n
    rw [he]
    exact BoundedContinuousFunction.norm_coe_le_norm v n
  · apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
    intro n
    rw [← he]
    exact BoundedContinuousFunction.norm_coe_le_norm _ n

theorem rotation_base (α : ℝ) (c : ℂ) :
    RegularInput.rotation α (c • RegularInput.basis 1) = c • RegularInput.basis 1 := by
  apply BoundedContinuousFunction.ext
  intro n
  rw [RegularInput.rotation_apply, BoundedContinuousFunction.smul_apply]
  by_cases hn : n = 1
  · subst n
    simp [RegularInput.phase]
  · simp [RegularInput.basis_apply, hn]

theorem rotation_fix (R α : ℝ) :
    RegularInput.rotation α (RegularInput.base R) = RegularInput.base R :=
  rotation_base α _

theorem rotation_dist (α : ℝ) (v w : RegularInput.V) :
    dist (RegularInput.rotation α v) (RegularInput.rotation α w) = dist v w := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, rotation_norm]

theorem rotation_dist_base (R α : ℝ) (v : RegularInput.V) :
    dist (RegularInput.rotation α v) (RegularInput.base R) = dist v (RegularInput.base R) := by
  simpa only [rotation_fix] using rotation_dist α v (RegularInput.base R)

theorem rotation_mem_ball {R δ : ℝ} {v : RegularInput.V}
    (hv : v ∈ Metric.ball (RegularInput.base R) δ) (α : ℝ) :
    RegularInput.rotation α v ∈ Metric.ball (RegularInput.base R) δ := by
  rwa [Metric.mem_ball, rotation_dist_base, ← Metric.mem_ball]

end FPW.CenterRotation
