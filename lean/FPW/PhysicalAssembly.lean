import FPW.Geometry
import FPW.Radiation
import FPW.ShapeGeometry

noncomputable section
namespace FPW

open Set Metric

theorem ShapeGeometry.shared {A M : ℝ} {N : ℕ} {H O : Set ℂ}
    (h : ShapeGeometry A H O) (r : RingGeometry M (2*A) N) :
    SharedGeometry (H ∪ microArray M N) (O ∪ microArray M N) := by
  refine ⟨H,O,microArray M N,h.inner_jordan,h.outer_jordan,h.nested,h.gap,rfl,rfl,?_,
    N,ringCenter,microRadius M,r.n_pos,r.radius_pos,rfl,fun _ _ hij => r.pairwise_disjoint hij⟩
  have hcl : closure (microArray M N) ⊆ ⋃ j : Fin N, microClosedDisk M j := by
    apply closure_minimal _ (isClosed_iUnion_of_finite fun j => isClosed_closedBall)
    exact iUnion_mono fun _ => ball_subset_closedBall
  rw [disjoint_left]
  intro x hx hy
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hcl hx)
  exact disjoint_left.mp (r.center_disjoint j) hj (h.outer_bound hy)

/-- Both experiments share the very same array and complex fields.
The free regular field v is used only on the closed central ball. -/
theorem assemble_normalized {M A : ℝ} {N : ℕ} {H O : Set ℂ}
    {v s W F G : Field} {z : ℂ}
    (hS : ShapeGeometry A H O)
    (hR : RingGeometry M (2*A) N)
    (hs : Radiator 1 H s F)
    (hw : Radiator 1 (microArray M N) W G)
    (hinner : ∀ x ∈ frontier H, v x + s x = 0)
    (houter : ∀ x ∈ frontier O, v x + s x = 0)
    (hmicro : ∀ x ∈ frontier (microArray M N), W x = -(planeWave 1 1 x + z * s x))
    (hfeedback : ∀ x ∈ closedBall (0:ℂ) (2*A), z * v x = planeWave 1 1 x + W x) :
    NestedCollision 1 1 := by
  let R := microArray M N
  let σ := z • s + W
  have hfield : Radiator 1 (H ∪ R) σ (z • F + G) :=
    (hs.smul z).add hw hS.inner_jordan.2.2.1 (microArray_bounded M N)
  have hZ : ∀ x ∈ frontier R, total 1 1 σ x = 0 := by
    intro x hx
    change planeWave 1 1 x + (z * s x + W x) = 0
    rw [hmicro x hx]
    ring
  have hC : ∀ D : Set ℂ, closure D ⊆ closedBall (0:ℂ) (2*A) →
      (∀ x ∈ frontier D, v x + s x = 0) → ∀ x ∈ frontier (D ∪ R), total 1 1 σ x = 0 := by
    intro D hb ht x hx
    rcases frontier_union_subset D R hx with hx | hx
    · have hc := hfeedback x (hb (frontier_subset_closure hx.1))
      change planeWave 1 1 x + (z * s x + W x) = 0
      calc
        _ = planeWave 1 1 x + W x + z * s x := by ring
        _ = z * (v x + s x) := by rw [← hc,mul_add]
        _ = 0 := by rw [ht x hx.1,mul_zero]
    · exact hZ x hx.2
  have hu := hfield.solution (norm_one : ‖(1:ℂ)‖ = 1) (hC H hS.inner_bound hinner)
  have hi := hR.strict hS.strict hS.outer_bound
  exact ⟨H ∪ R,O ∪ R,σ,z • F + G,
    hR.admissible hS.inner_connected hS.inner_bound hS.inner_jordan,
    hR.admissible hS.outer_connected hS.outer_bound hS.outer_jordan,
    hi,hu,hu.enlarge hi.1 (hC O hS.outer_bound houter), hS.shared hR⟩

/-- The feedback is tested only on physical points in the common central ball.
No extension of the regular background to the array is used. -/
theorem resolve_array_input {V Y : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup Y] [Module ℂ Y] (J : V →ₗ[ℂ] Field) (K : Y →ₗ[ℂ] V)
    (W : Y →ₗ[ℂ] Field) {p : Field} {f v : V} {p₀ s₀ : Y}
    {z : ℂ} {D : Set ℂ}
    (hK : ∀ g, EqOn (J (K g)) (W g) D)
    (hfree : EqOn (z • J f) (p + W p₀) D)
    (hv : v = f + K s₀) :
    EqOn (z • J v) (p + W (p₀ + z • s₀)) D := by
  intro x hx
  have hq : z * J f x = p x + W p₀ x := hfree hx
  rw [hv, map_add, map_add, map_smul]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [hK s₀ hx,mul_add,hq]
  ring

end FPW
