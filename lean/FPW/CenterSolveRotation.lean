import FPW.CenterCovariance
import FPW.WallSolve
import FPW.IncomingTrace

/-!
# Covariance of the actual inner-wall solve

The regular incident trace and the single-layer inversion are both those
of the physical operators. The angular shift of a solved density satisfies
the rotated equation. Local uniqueness identifies it with the density
computed directly at the rotated parameters. The neighborhood is uniform
in the incident coefficient vector and the real rotation angle.
-/

noncomputable section
namespace FPW.CenterRotation

open Set Filter MeasureTheory ModeBanach CircleSelf Metric
open scoped Real Topology

local instance : Fact (0 < (2 : ℝ) * π) := ⟨by positivity⟩

variable {D L : ℝ} {s : ℕ}

/-- The circle density has exactly the same signed phase as the incident
coefficients. In particular the two resonant signs transform differently. -/
theorem shift_coeff_phase (α : ℝ) (f : LogCircleL2) (n : ℤ) :
    fourierCoeff (shift α f) n =
      RegularInput.phase α n * fourierCoeff f n := by
  rw [shift_coeff, wallPhase, CrossDisk.fourier_real_arg, ← Complex.exp_add, RegularInput.phase]
  push_cast
  congr 2
  ring

theorem shift_plus_one (α : ℝ) (f : LogCircleL2) :
    fourierCoeff (shift α f) 1 = fourierCoeff f 1 := by
  simp [shift_coeff_phase, RegularInput.phase]

theorem shift_minus_one (α : ℝ) (f : LogCircleL2) :
    fourierCoeff (shift α f) (-1) =
      wallPhase (2 * α) * fourierCoeff f (-1) := by
  rw [shift_coeff_phase, RegularInput.phase, wallPhase]
  push_cast
  congr 2
  ring

/-- The inverse has the physical Dirichlet minus sign. -/
def ρ (D : ℝ) (hL : 0 ≤ L) (hs : 4 ≤ s) (g : Space) :
    RegularInput.V →L[ℂ] LogCircleL2 :=
  (WallSolve.response hL hs g).comp (IncidentRead.incoming D besselJ1First hL hs g)

theorem ρ_apply (D : ℝ) (hL : 0 ≤ L) (hs : 4 ≤ s) (g : Space) (v : RegularInput.V) :
    ρ D hL hs g v =
      WallSolve.response hL hs g (IncidentRead.incoming D besselJ1First hL hs g v) := rfl

theorem wall_operator_ae (hL : 0 ≤ L) (hs : 4 ≤ s) :
    ∀ᶠ g in 𝓝 (0 : Space), RealizesLayer hL hs g (WallSolve.A hL hs g) := by
  filter_upwards [WallSolve.A_ae hL hs] with g hg f
  have h := hg f
  rw [WallSolve.layer_eq hL hs, WallSolve.wall_eq_y hL hs] at h
  exact h

theorem incoming_operator_ae (hD : besselJ1First < D) (hL : 0 ≤ L) (hs : 4 ≤ s) :
    ∀ᶠ g in 𝓝 (0 : Space),
      RealizesIncident hL hs D g (IncidentRead.incoming D besselJ1First hL hs g) :=
  IncidentRead.incoming_ae besselJ1_first_two.1 hD hL hs

theorem eventually_ρ_rotate (hD : besselJ1First < D) (hL : 0 ≤ L) (hs : 4 ≤ s) :
    ∀ᶠ g in 𝓝 (0 : Space), ∀ (α : ℝ) (v : RegularInput.V),
      ρ D hL hs (rotate α g) (RegularInput.rotation α v) = shift α (ρ D hL hs g v) :=
  eventually_density_rotate hL hs D (wall_operator_ae hL hs) (incoming_operator_ae hD hL hs)
    (WallSolve.response_iff hL hs)

theorem eventually_layer_rotate (hD : besselJ1First < D) (hL : 0 ≤ L) (hs : 4 ≤ s) :
    ∀ᶠ g in 𝓝 (0 : Space), ∀ (α : ℝ) (v : RegularInput.V) (x : ℂ),
      WallSolve.layer L s (rotate α g) (ρ D hL hs (rotate α g) (RegularInput.rotation α v))
        (wallPhase α * x) = wallPhase α * WallSolve.layer L s g (ρ D hL hs g v) x := by
  filter_upwards [eventually_ρ_rotate hD hL hs] with g hg α v x
  rw [hg, WallSolve.layer_eq hL hs, WallSolve.layer_eq hL hs]
  exact scatter_rotate hL hs α g (ρ D hL hs g v) x

theorem eventually_incoming_continuous (hD : besselJ1First < D) (hL : 0 ≤ L)
    (hs : 4 ≤ s) :
    ∀ᶠ g in 𝓝 (0 : Space), ∀ v : RegularInput.V, Continuous (fun t =>
      RegularInput.evaluate D v (IncidentWallBasis.y besselJ1First hL hs g t)) := by
  have hc := (IncidentWallBasis.X_analyticAt besselJ1First
    (IncidentWallBasis.inner_mem hL) hs 0).continuousAt
  filter_upwards [hc.norm.eventually
    (gt_mem_nhds (IncidentRead.inner_bound besselJ1_first_two.1 hD hL hs))] with g hg v
  refine (RegularInput.evaluate_helmholtz D v).1.continuousOn.comp_continuous
    (IncidentWallBasis.y_continuous _ _ _ _) ?_
  intro t
  induction t using QuotientAddGroup.induction_on with
  | _ θ =>
    rw [IncidentWallBasis.y_real, mem_ball_zero_iff]
    exact (BoundedContinuousFunction.norm_coe_le_norm _ θ).trans_lt hg

theorem eventually_inner_zero (hD : besselJ1First < D) (hL : 0 ≤ L) (hs : 4 ≤ s) :
    ∀ᶠ g in 𝓝 (0 : Space), ∀ v : RegularInput.V,
      InnerZero hL hs D g v (ρ D hL hs g v) := by
  filter_upwards [WallSolve.response_pointwise hL hs, incoming_operator_ae hD hL hs,
    eventually_incoming_continuous hD hL hs] with g hb hi hc v t
  have h := hb _ _ (hc v) (hi v) (t : LogTheta)
  rw [WallSolve.layer_eq hL hs, WallSolve.wall_eq_y hL hs, IncidentWallBasis.y_real,
    IncidentWallBasis.X_inner besselJ1First hL hs] at h
  exact h

theorem eventually_inner_zero_layer (hD : besselJ1First < D) (hL : 0 ≤ L) (hs : 4 ≤ s) :
    ∀ᶠ g in 𝓝 (0 : Space), ∀ (v : RegularInput.V) (t : ℝ),
      let x := recoveredWall besselJ1First (ev L 0 s) g t
      RegularInput.evaluate D v x + WallSolve.layer L s g (ρ D hL hs g v) x = 0 := by
  filter_upwards [eventually_inner_zero hD hL hs] with g h v t
  dsimp only
  rw [WallSolve.layer_eq hL hs]
  exact h v t

/-- Transfer a true zero of the total field on the moving middle wall. -/
theorem eventually_middle_zero (hD : besselJ1First < D) (hL : 0 ≤ L) (hs : 4 ≤ s) (b : ℝ) :
    ∀ᶠ g in 𝓝 (0 : Space), ∀ (α : ℝ) (v : RegularInput.V),
      (∀ t, field hL hs D g v (ρ D hL hs g v) (recoveredWall b (ev L L s) g t) = 0) →
      ∀ t, field hL hs D (rotate α g) (RegularInput.rotation α v)
        (ρ D hL hs (rotate α g) (RegularInput.rotation α v))
        (recoveredWall b (ev L L s) (rotate α g) t) = 0 := by
  filter_upwards [eventually_ρ_rotate hD hL hs] with g h α v hv t
  rw [h, field_rotate_wall hL hs D α b (show L ∈ Icc 0 (2*L) from ⟨hL, by linarith⟩),
    hv, mul_zero]

/-- A single shape radius suffices for all inputs and all
real rotation angles. The bound does not involve the array parameters. -/
theorem exists_uniform_shape_radius (hD : besselJ1First < D) (hL : 0 ≤ L) (hs : 4 ≤ s) :
    ∃ r : ℝ, 0 < r ∧ ∀ g ∈ closedBall (0 : Space) r,
      (∀ (α : ℝ) (v : RegularInput.V),
        ρ D hL hs (rotate α g) (RegularInput.rotation α v) = shift α (ρ D hL hs g v)) ∧
      (∀ v : RegularInput.V, InnerZero hL hs D g v (ρ D hL hs g v)) ∧
      (∀ (v : RegularInput.V) (H : Set ℂ), Jordan H →
        frontier H = range (recoveredWall besselJ1First (ev L 0 s) g) →
        ∃ F, Radiator 1 H (WallSolve.layer L s g (ρ D hL hs g v)) F) := by
  have h := (eventually_ρ_rotate hD hL hs).and
    ((eventually_inner_zero hD hL hs).and (WallSolve.layer_radiator hL hs))
  obtain ⟨r, hr, hg⟩ := nhds_basis_closedBall.eventually_iff.mp h
  refine ⟨r, hr, fun g hgr => ?_⟩
  obtain ⟨ha, hb, hc⟩ := hg hgr
  exact ⟨ha, hb, fun v H hH hw => ⟨_, hc _ H hH hw⟩⟩

theorem eventually_covariant {w : WallProblem RegularInput.V}
    (hc : RegularInput.Coordinates w) (hD : besselJ1First < D) (hL : 0 ≤ L) (hs : 4 ≤ s)
    (hσ : ∀ (g : Space) (v : RegularInput.V),
      w.σ g v = WallSolve.layer L s g (ρ D hL hs g v)) :
    ∀ᶠ g in 𝓝 (0 : Space), CovariantAt w g := by
  filter_upwards [eventually_layer_rotate hD hL hs] with g hg α v x
  rw [hσ, hσ, hc.orbit]
  exact hg α v x

theorem eventually_problem_middle_zero {w : WallProblem RegularInput.V}
    (hc : RegularInput.Coordinates w) (hD : besselJ1First < D) (hL : 0 ≤ w.L) (hs : 4 ≤ w.s)
    (hσ : ∀ (g : Space) (v : RegularInput.V),
      w.σ g v = WallSolve.layer w.L w.s g (ρ D hL hs g v)) :
    ∀ᶠ g in 𝓝 (0 : Space), ∀ (α : ℝ) (v : RegularInput.V),
      (∀ t, w.total (g, v) (w.outer g t) = 0) →
      ∀ t, w.total (rotate α g, w.rot α v) (w.outer (rotate α g) t) = 0 := by
  filter_upwards [eventually_covariant hc hD hL hs hσ] with g h α v
  exact middle_zero hc hL (by omega) h α v

end FPW.CenterRotation
