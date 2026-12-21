import FPW.WallSolution
import FPW.LogCircle

/-!
# Continuous physical traces and rotations

The pointwise zero test needs only the usual Fourier coefficients of a
continuous circular trace.  Rotation covariance is checked on the physical
field on the selected middle curve.  No separate covariance of the weighted
solution operator is required.
-/

noncomputable section

namespace FPW.WallSolution

open Set Filter Topology AddCircle
open scoped Real NNReal
open WarpCylinder ModeBanach

local instance : Fact (0 < (2 : ℝ) * π) := ⟨by positivity⟩

variable {L a d : ℝ} {q : ℕ}

/-- The actual physical point at a height and an angular parameter. -/
def point (L a : ℝ) (q : ℕ) (g : Space) (x θ : ℝ) : ℂ :=
  P a (coeff L q g) (coord x θ)

theorem point_rotate (a : ℝ) (hq : 4 ≤ q) {x : ℝ} (hx : x ∈ Icc 0 (2*L))
    (g : Space) (α θ : ℝ) :
    point L a q (rotate α g) x θ = wallPhase α * point L a q g x (θ-α) := by
  have he : wallPhase θ = wallPhase α * wallPhase (θ-α) := by
    rw [wallPhase, wallPhase, wallPhase, ← Complex.exp_add, Complex.ofReal_sub]
    congr 1
    ring
  unfold point
  rw [P_recoveredWall a _ hq (coord_mem hx θ), P_recoveredWall a _ hq (coord_mem hx (θ-α)),
    coord_re, coord_re, coord_im, coord_im, recoveredWall, recoveredWall,
    ev_shift hx (by omega : 3 ≤ q), he]
  ring

/-- A circle with its probability-Haar Fourier coefficients. -/
def Trace (L a : ℝ) (q : ℕ) (g : Space) (F : ℂ → ℂ) (u : ℤ → ℝ → ℂ) (x : ℝ) : Prop :=
  ∃ Z : C(LogTheta, ℂ), (∀ θ : ℝ, Z (θ : LogTheta) = F (point L a q g x θ)) ∧
    ∀ n, fourierCoeff Z n = u n x

/-- Vanishing of *all* signed modes of a continuous trace implies pointwise
vanishing.  Summability follows from vanishing and need not be assumed. -/
theorem Trace.zero_iff {g : Space} {F : ℂ → ℂ} {u : ℤ → ℝ → ℂ} {x : ℝ}
    (h : Trace L a q g F u x) :
    (∀ n, u n x = 0) ↔ ∀ θ, F (point L a q g x θ) = 0 := by
  obtain ⟨Z, hZ, hc⟩ := h
  constructor
  · intro hm θ
    have hz : fourierCoeff Z = 0 := funext (fun n => (hc n).trans (hm n))
    have hs : Summable (fourierCoeff Z) := by rw [hz]; exact summable_zero
    have he := (has_pointwise_sum_fourier_series_of_summable hs (θ : LogTheta)).tsum_eq
    rw [← hZ, ← he]
    simp [hz]
  · intro hF n
    have hzero : ∀ t : LogTheta, Z t = 0 := by
      intro t
      let θ := ((equivIco (2*π) 0 t).val : ℝ)
      have ht : (θ : LogTheta) = t := coe_equivIco
      rw [← ht, hZ, hF]
    rw [← hc]
    simp [fourierCoeff, hzero]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {hL : 0 < L} {v₀ : V} {G : V → Space} {r δ : ℝ} {K : ℝ≥0}
  {U : Space × V → StripPacked (2*L)} {u du : Space × V → ℤ → ℝ → ℂ}
  {F : Space × V → ℂ → ℂ}

/-- A statement about both actual zero curves of the same physical field. -/
theorem Solved.two_traces (h : Solved hL a d q v₀ U u du G r δ K)
    {v : V} (hv : v ∈ Metric.ball v₀ δ)
    (hi : Trace L a q (G v) (F (G v,v)) (u (G v,v)) 0)
    (hm : Trace L a q (G v) (F (G v,v)) (u (G v,v)) L) :
    (∀ θ, F (G v,v) (point L a q (G v) 0 θ) = 0) ∧
      (∀ θ, F (G v,v) (point L a q (G v) L θ) = 0) := by
  have hg := (h.branch.small v hv).trans (half_lt_self h.branch.shape_pos)
  exact ⟨hi.zero_iff.mp (h.comparison v hv _ hg).1.physical.inner_zero,
    hm.zero_iff.mp (h.zero v hv).1⟩

/-- Real analyticity of physical curves via uniqueness in the fixed input
problem. The physical rotation law is only needed on the middle curve. -/
theorem Solved.analytic_of_trace (h : Solved hL a d q v₀ U u du G r δ K)
    (hq : 4 ≤ q) {v : ℝ → V} (hv₀ : v 0 ∈ Metric.ball v₀ δ) (hv : AnalyticAt ℝ v 0)
    (htr : ∀ w ∈ Metric.ball v₀ δ, ∀ g : Space, ‖g‖ < r →
      Trace L a q g (F (g,w)) (u (g,w)) L)
    (hcov : ∀ᶠ α in 𝓝 (0 : ℝ), ∀ θ,
      F (rotate α (G (v 0)),v α) (wallPhase α * point L a q (G (v 0)) L θ) =
        wallPhase α * F (G (v 0),v 0) (point L a q (G (v 0)) L θ))
    {x : ℝ} (hx : x ∈ Icc 0 (2*L)) :
    AnalyticOnNhd ℝ (point L a q (G (v 0)) x) univ := by
  refine h.analytic_parametrization hq hv₀ hv ?_ hx
  have hg := (h.branch.small _ hv₀).trans (half_lt_self h.branch.shape_pos)
  have hz := (htr _ hv₀ _ hg).zero_iff.mp (h.zero _ hv₀).1
  have hb : ∀ᶠ α in 𝓝 (0 : ℝ), v α ∈ Metric.ball v₀ δ :=
    hv.continuousAt (Metric.isOpen_ball.mem_nhds hv₀)
  have hmid : L ∈ Icc 0 (2*L) := ⟨hL.le, by linarith⟩
  filter_upwards [hb, hcov] with α hα hc
  have hrot := htr (v α) hα (rotate α (G (v 0))) ((rotate_norm α _).trans_lt hg)
  have hnew := hrot.zero_iff.mpr (fun θ => by rw [point_rotate a hq hmid, hc, hz, mul_zero])
  intro n
  rw [hnew, (h.zero _ hv₀).1, mul_zero]

end FPW.WallSolution
