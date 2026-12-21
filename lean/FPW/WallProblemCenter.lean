import FPW.WallProblemBase
import FPW.CenterParameters
import FPW.CenterCovariance
import FPW.CenterCoupling
import FPW.RegularHelmholtz
import FPW.CenterEndpoint

/-!
# Assembly of the two actual central layers

The circular radii, the two marked walls, the evaluation scale and both
source maps are fixed once. The same density is used for the inner boundary,
the outer observations, and the array return map.
-/

noncomputable section

namespace FPW.CenterParameters

open Filter Set Topology Metric ModeBanach
open RegularInput

abbrev Density := Space → RegularInput.V →L[ℂ] LogCircleL2

def centerField (ρ : Density) (g : Space) (v : RegularInput.V) : Field :=
  sigma g (WallDiagonal.outer (ρ g v)) (WallDiagonal.inner (ρ g v))

/-- The projected slot is set by withResidual after the two neighborhoods
are chosen. No hypothesis is made about this slot in the nominal problem. -/
def nominal (S : Space → RegularInput.V → Field) (rg rv : ℝ) :
    WallProblem RegularInput.V where
  a := a
  b := b
  A := A
  L := L
  s := s
  gRadius := rg
  vRadius := rv
  v₀ := base (4*A)
  J := (evaluate (4*A)).restrictScalars ℝ
  σ := S
  Φ := fun _ => 0
  rot := fun α => (rotation α).toLinearMap

def InnerCondition (ρ : Density) : Prop :=
  ∀ᶠ g in 𝓝 (0 : Space), ∀ v : RegularInput.V,
    CenterRotation.InnerZero hL.le hs (4*A) g v (ρ g v)

def Rotates (ρ : Density) : Prop :=
  ∀ᶠ g in 𝓝 (0 : Space), ∀ (α : ℝ) (v : RegularInput.V),
    ρ (rotate α g) (rotation α v) = CenterRotation.shift α (ρ g v)

variable {ρ : Density} {S : Space → RegularInput.V → Field}

theorem incident_local (v : RegularInput.V) :
    Helmholtz 1 (evaluate (4*A) v) (ball 0 A) :=
  (evaluate_helmholtz (4*A) v).mono (ball_subset_ball (by linarith only [hA]))

theorem nominal_localCylinder (rg rv : ℝ)
    (hσ : ∀ g v, S g v = sigma g (WallDiagonal.outer (ρ g v)) (WallDiagonal.inner (ρ g v)))
    (hi : InnerCondition ρ) :
    (nominal S rg rv).LocalCylinder := by
  have hf : Tendsto (fun p : Space × RegularInput.V => p.1)
      (𝓝 ((0 : Space),base (4*A))) (𝓝 0) := continuous_fst.continuousAt
  unfold InnerCondition at hi
  unfold WallProblem.LocalCylinder
  filter_upwards [hf.eventually eventually_marked, hf.eventually hi] with p hm hz
  obtain ⟨e, he⟩ := hm
  let y := ρ p.1 p.2
  have ht : (nominal S rg rv).total p =
      evaluate (4*A) p.2 + sigma p.1 (WallDiagonal.outer y) (WallDiagonal.inner y) := by
    change evaluate (4*A) p.2 + S p.1 p.2 = _
    rw [hσ]
  have hh := he.local_cylinder (incident_local p.2) (WallDiagonal.outer y) (WallDiagonal.inner y)
  refine ⟨?_, ?_, ?_⟩
  · unfold WallProblem.Cylinder WallProblem.U WallProblem.Ux
    rw [ht]
    exact hh.1
  · unfold WallProblem.Ux
    rw [ht]
    exact hh.2
  · rw [ht]
    exact hz p.2

theorem nominal_physical
    (hσ : ∀ g v, S g v = sigma g (WallDiagonal.outer (ρ g v)) (WallDiagonal.inner (ρ g v)))
    (hr : Rotates ρ) :
    ∃ rg : ℝ, 0 < rg ∧ ∀ rv : ℝ, 0 < rv → (nominal S rg rv).PhysicalLaws := by
  obtain ⟨rg, hg, hall⟩ := exists_rotating_radius (P := fun g =>
    ∀ (α : ℝ) (v : RegularInput.V), ρ (rotate α g) (rotation α v) =
      CenterRotation.shift α (ρ g v)) hr
  refine ⟨rg, hg, fun rv hv =>
    ⟨ha, hab, hbA, by exact Nat.le_trans (by decide : 3 ≤ 4) hs, hg, hv,
      rotation_zero, CenterRotation.rotation_fix (4*A), CenterRotation.rotation_norm, ?_, ?_⟩⟩
  · intro v _
    filter_upwards with α
    intro _ g hmem hzero t
    have he := (hall g hmem).1 α v
    have ht (u : Space) (w : RegularInput.V) : (nominal S rg rv).total (u,w) =
        CenterRotation.field hL.le hs (4*A) u w (ρ u w) := by
      change evaluate (4*A) w + S u w = _
      rw [hσ]
      rfl
    have hh := hzero (t-α)
    rw [ht] at hh
    change (nominal S rg rv).total (rotate α g, rotation α v) (outer (rotate α g) t) = 0
    rw [ht, he, outer, CenterRotation.field_rotate_wall hL.le hs (4*A) α b
      (show L ∈ Icc 0 (2*L) from ⟨hL.le, by linarith only [hL]⟩)]
    exact (congrArg (wallPhase α * ·) hh).trans (mul_zero _)
  · intro g hmem v _ H hH hw
    change ∃ F, Radiator 1 H (S g v) F
    rw [hσ]
    exact ⟨_, (hall g hmem).2.1.radiator _ _ hH hw⟩

theorem nominal_base (rg rv : ℝ) (hzero : S 0 (base (4*A)) = 0) :
    (nominal S rg rv).BaseCollar :=
  WallProblem.baseCollar_eval _ (D := 4*A) (show b < 4*A by linarith only [hbA,hA])
    rfl hzero

/-- The two real-linear density maps used in the return to the array. -/
def returnDensity (D : LogCircleL2 →L[ℂ] LogCircleL2) (ρ : Density)
    (g : Space) : RegularInput.V →L[ℝ] LogCircleL2 :=
  (D.restrictScalars ℝ).comp ((ρ g).restrictScalars ℝ)

theorem returnDensity_analytic (D : LogCircleL2 →L[ℂ] LogCircleL2)
    (hρ : AnalyticAt ℝ ρ 0) : AnalyticAt ℝ (returnDensity D ρ) 0 := by
  let m : (RegularInput.V →L[ℂ] LogCircleL2) →L[ℝ] RegularInput.V →L[ℝ] LogCircleL2 :=
    ContinuousLinearMap.restrictScalarsL ℂ RegularInput.V LogCircleL2 ℝ ℝ
  have hm := ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := RegularInput.V →L[ℂ] LogCircleL2)
    (F := RegularInput.V →L[ℝ] LogCircleL2) m (ρ 0)
  have ht : AnalyticAt ℝ (fun g => (ρ g).restrictScalars ℝ) 0 := hm.comp hρ
  exact (((ContinuousLinearMap.compL ℝ RegularInput.V LogCircleL2 LogCircleL2)
    (D.restrictScalars ℝ)).analyticAt _).comp ht

/-- This uses the same two source circles and the same densities as the
regularity and radiation proofs. -/
theorem nominal_reduction
    (hσ : ∀ g v, S g v = sigma g (WallDiagonal.outer (ρ g v)) (WallDiagonal.inner (ρ g v)))
    (hρ : AnalyticAt ℝ ρ 0) (hi : InnerCondition ρ) (hr : Rotates ρ)
    (hzero : S 0 (base (4*A)) = 0)
    (hdir : WallSolution.PhysicalDirections L b C d R s
      (nominal S 1 1).u (base (4*A))) :
    AllParameterCounterexamples := by
  obtain ⟨rg, _, hp⟩ := nominal_physical hσ hr
  let w := nominal S rg 1
  have hobs : w.OuterData := outerData w ρ hρ rfl rfl rfl rfl hσ
  have hbase : w.BaseCollar := nominal_base rg 1 hzero
  have hcy : w.LocalCylinder := nominal_localCylinder rg 1 hσ hi
  obtain ⟨r, δ, _, _, hw, hΦ, hz, hd⟩ :=
    w.withResidual_bessel transfer (hp 1 one_pos) gap_eq hs jb hbase hcy hobs hdir
  let W := w.withResidual hL d r δ
  have hc : Coordinates W := ⟨rfl,rfl,rfl⟩
  refine with_center_layers (w := W) hw hc transfer hΦ hz hd hs
    (returnDensity_analytic WallDiagonal.outer hρ)
    (returnDensity_analytic WallDiagonal.inner hρ) ?_
  intro g _ v _ x _
  exact congrFun (hσ g v) x

/-- Reduced to the actual central density family, its two invariant trace
properties, the circular base value and the directional identities. -/
theorem center_reduction (ρ : Density)
    (hρ : AnalyticAt ℝ ρ 0) (hi : InnerCondition ρ) (hr : Rotates ρ)
    (hzero : centerField ρ 0 (base (4*A)) = 0)
    (hdir : WallSolution.PhysicalDirections L b C d R s
      (nominal (centerField ρ) 1 1).u (base (4*A))) :
    AllParameterCounterexamples :=
  nominal_reduction (fun _ _ => rfl) hρ hi hr hzero hdir

end FPW.CenterParameters
