import FPW.PhysicalAssembly
import FPW.CoupledSelection

/-!
Two independent local boundary problems in the normalization k = 1, d = 1.
A regular input is only evaluated on a fixed ball. No values of it are needed
at the microdisks. A central outgoing wave is fed to the disks by its trace.

These are interfaces for analytic constructions, not existence assertions.
-/
noncomputable section
namespace FPW
open Filter Set Metric ModeBanach
open scoped Topology NNReal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y]

/-- Local physical data on the two walls. -/
structure WallProblem (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  a : ℝ
  b : ℝ
  A : ℝ
  L : ℝ
  s : ℕ
  gRadius : ℝ
  vRadius : ℝ
  v₀ : V
  J : V →ₗ[ℝ] Field
  σ : Space → V → Field
  Φ : Space × V → Space
  rot : ℝ → V →ₗ[ℝ] V

namespace WallProblem

variable (w : WallProblem V)

def inner (g : Space) := recoveredWall w.a (ev w.L 0 w.s) g
def outer (g : Space) := recoveredWall w.b (ev w.L w.L w.s) g

structure LocalLaws (w : WallProblem V) : Prop where
  a_pos : 0 < w.a
  ab : w.a < w.b
  bA : w.b ≤ w.A
  L_pos : 0 < w.L
  regularity : 3 ≤ w.s
  g_pos : 0 < w.gRadius
  v_pos : 0 < w.vRadius
  rot_zero : ∀ v, w.rot 0 v = v
  covariance : ∀ v ∈ ball w.v₀ w.vRadius, ∀ᶠ α in 𝓝 (0 : ℝ),
    ∀ g ∈ closedBall (0 : Space) w.gRadius, w.Φ (g,v) = 0 →
      w.Φ (rotate α g,w.rot α v) = 0
  inner_trace : ∀ g ∈ closedBall (0 : Space) w.gRadius, ∀ v ∈ ball w.v₀ w.vRadius,
    ∀ t, w.J v (w.inner g t) + w.σ g v (w.inner g t) = 0
  outer_trace : ∀ g ∈ closedBall (0 : Space) w.gRadius, ∀ v ∈ ball w.v₀ w.vRadius,
    w.Φ (g,v) = 0 → ∀ t, w.J v (w.outer g t) + w.σ g v (w.outer g t) = 0
  radiation : ∀ g ∈ closedBall (0 : Space) w.gRadius, ∀ v ∈ ball w.v₀ w.vRadius,
    ∀ H, Jordan H → frontier H = range (w.inner g) → ∃ F, Radiator 1 H (w.σ g v) F

/-- The finite array is tested with one plane wave and the scattered
field of the small central obstacle. W is complex linear. -/
structure ArrayLaws (w : WallProblem V) (M N : ℕ) (K : Y →L[ℝ] V)
    (P : Space → V →L[ℝ] Y) (f : V) where
  gain : ℂ
  nonzero : gain ≠ 0
  p₀ : Y
  B : Y →ₗ[ℂ] Field
  W : Y →ₗ[ℂ] Field
  outgoing : ∀ y, ∃ G, Radiator 1 (microArray M N) (W y) G
  trace : ∀ y, ∀ x ∈ frontier (microArray M N), W y x = -B y x
  plane : EqOn (B p₀) (planeWave 1 1) (frontier (microArray M N))
  central : ∀ g ∈ closedBall (0 : Space) w.gRadius, ∀ v ∈ ball w.v₀ w.vRadius,
    EqOn (B (P g v)) (w.σ g v) (frontier (microArray M N))
  restriction : ∀ y, EqOn (w.J (K y)) (W y) (closedBall (0 : ℂ) (2*w.A))
  free : EqOn (gain • w.J f) (planeWave 1 1 + W p₀) (closedBall (0 : ℂ) (2*w.A))
  rotated_free : AnalyticAt ℝ (fun α => w.rot α f) 0
  rotated_layer : ∀ y, AnalyticAt ℝ (fun α => w.rot α (K y)) 0

variable {w} {K : Y →L[ℝ] V} {P : Space → V →L[ℝ] Y}
  {g : Space} {v f : V} {M N : ℕ}

theorem ArrayLaws.feedback (a : w.ArrayLaws M N K P f)
    (hv : v = f + K (P g v)) :
    EqOn (a.gain • w.J v) (planeWave 1 1 + a.W (a.p₀ + a.gain • P g v))
      (closedBall (0 : ℂ) (2*w.A)) := by
  intro x hx
  have eq : a.gain * w.J f x = planeWave 1 1 x + a.W a.p₀ x := a.free hx
  have eq' : w.J v x = w.J f x + w.J (K (P g v)) x := by
    calc
      _ = w.J (f + K (P g v)) x := congrArg (fun u => w.J u x) hv
      _ = _ := by rw [map_add]; rfl
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, map_add, map_smul]
  rw [eq', a.restriction _ hx, mul_add, eq]
  ring

theorem ArrayLaws.rotated (a : w.ArrayLaws M N K P f) (hv : v = f + K (P g v)) :
    AnalyticAt ℝ (fun α => w.rot α v) 0 := by
  have e : (fun α => w.rot α v) = fun α => w.rot α f + w.rot α (K (P g v)) := by
    funext α
    rw [← map_add]
    exact congrArg (w.rot α) hv
  rw [e]
  exact a.rotated_free.add (a.rotated_layer _)

theorem ArrayLaws.micro_trace (a : w.ArrayLaws M N K P f)
    (hg : g ∈ closedBall 0 w.gRadius) (hv : v ∈ ball w.v₀ w.vRadius) :
    ∀ x ∈ frontier (microArray M N),
      a.W (a.p₀ + a.gain • P g v) x = -(planeWave 1 1 x + a.gain * w.σ g v x) := by
  intro x hx
  rw [a.trace _ _ hx, map_add, map_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, a.plane hx, a.central g hg v hv hx]

/-- Covariance is needed only for the chosen small zero. Local uniqueness
allows us to apply the orbit lemma even if its radius is initially larger
than the radius on which we have a physical interpretation of Φ. -/
theorem LocalLaws.recover (h : w.LocalLaws)
    {G : V → Space} {r δ : ℝ} {l : ℝ≥0}
    (hG : IsImplicitWall w.Φ w.v₀ G r δ l)
    (hv : v ∈ ball w.v₀ w.vRadius) (hv' : v ∈ ball w.v₀ δ)
    (hg : G v ∈ closedBall 0 w.gRadius)
    (har : AnalyticAt ℝ (fun α => w.rot α v) 0)
    (hη : traceBound w.s * ‖G v‖ ≤ 1/8)
    (hgap : (w.a+w.b) * (traceBound w.s * ‖G v‖) ≤ (w.b-w.a)/4) :
    ∃ H O : Set ℂ, ShapeGeometry w.A H O ∧
      frontier H = range (w.inner (G v)) ∧ frontier O = range (w.outer (G v)) := by
  have hcov : ∀ᶠ α in 𝓝 (0 : ℝ), ∀ y, ‖y‖ < r → w.Φ (y, w.rot 0 v) = 0 →
      w.Φ (rotate α y,w.rot α v) = 0 := by
    rw [h.rot_zero]
    filter_upwards [h.covariance v hv] with α hα
    intro y hy hzero
    rw [← hG.unique v hv' y hy hzero]
    exact hα _ hg (hG.projected_zero v hv')
  obtain ⟨e,_,_,hi,ho,hS⟩ := shapeGeometry_of_implicit hG
    (v := fun α => w.rot α v) (by rw [h.rot_zero]; exact hv') har hcov
    h.a_pos h.ab h.bA h.L_pos h.regularity
    (by rw [h.rot_zero]; exact hη) (by rw [h.rot_zero]; exact hgap)
  rw [h.rot_zero] at hi ho
  exact ⟨_,_,hS, by rw [← shapeWall_range _ h.a_pos]; exact congrArg range hi,
    by rw [← shapeWall_range _ (h.a_pos.trans h.ab)]; exact congrArg range ho⟩

theorem LocalLaws.realize (h : w.LocalLaws)
    (a : w.ArrayLaws M N K P f) (hring : RingGeometry M (2*w.A) N)
    {G : V → Space} {r δ : ℝ} {l : ℝ≥0}
    (hG : IsImplicitWall w.Φ w.v₀ G r δ l)
    (hv : v ∈ ball w.v₀ w.vRadius) (hv' : v ∈ ball w.v₀ δ)
    (hg : G v ∈ closedBall 0 w.gRadius)
    (hη : traceBound w.s * ‖G v‖ ≤ 1/8)
    (hgap : (w.a+w.b) * (traceBound w.s * ‖G v‖) ≤ (w.b-w.a)/4)
    (heq : v = f + K (P (G v) v)) : NestedCollision 1 1 := by
  obtain ⟨H,O,hS,hi,ho⟩ := h.recover hG hv hv' hg (a.rotated heq) hη hgap
  obtain ⟨F,hF⟩ := h.radiation _ hg v hv H hS.inner_jordan hi
  obtain ⟨G',hG'⟩ := a.outgoing (a.p₀ + a.gain • P (G v) v)
  apply assemble_normalized hS hring hF hG' (v := w.J v) (z := a.gain)
  · rw [hi]
    rintro _ ⟨t,rfl⟩
    exact h.inner_trace _ hg _ hv t
  · rw [ho]
    rintro _ ⟨t,rfl⟩
    exact h.outer_trace _ hg _ hv (hG.projected_zero _ hv') t
  · exact a.micro_trace hg hv
  · exact fun _ hx => a.feedback heq hx

end WallProblem
end FPW
