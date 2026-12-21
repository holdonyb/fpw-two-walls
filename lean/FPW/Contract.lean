import FPW.PlaneWave
import FPW.FarField
import FPW.JordanCircle

/-!
The exact proposition TS-FPW2D-v1 in the real plane identified with ℂ.
Fields are functions on the plane, with values on the obstacle itself unused.
No restriction is placed on the number of components.
-/
noncomputable section
namespace FPW
open Set

def exterior (D : Set ℂ) : Set ℂ := (closure D)ᶜ

def Admissible (D : Set ℂ) : Prop :=
  IsConnected (exterior D) ∧
  ∃ n : ℕ, ∃ U : Fin n → Set ℂ, D = ⋃ i, U i ∧
    (∀ i, Jordan (U i)) ∧
    (∀ i j, i ≠ j → Disjoint (closure (U i)) (closure (U j)))

theorem Admissible.isOpen {D : Set ℂ} (hD : Admissible D) : IsOpen D := by
  obtain ⟨_, _, _, rfl, h, _⟩ := hD
  exact isOpen_iUnion fun i => (h i).1

theorem exterior_anti {D E : Set ℂ} (h : D ⊆ E) : exterior E ⊆ exterior D :=
  compl_subset_compl.mpr (closure_mono h)

theorem exterior_open (D : Set ℂ) : IsOpen (exterior D) :=
  isClosed_closure.isOpen_compl

def total (k : ℝ) (d : ℂ) (s : Field) : Field := fun x => planeWave k d x + s x

/-- A sound-soft solution including the complex far-field pattern. -/
structure Solution (k : ℝ) (d : ℂ) (D : Set ℂ) (s F : Field) : Prop where
  pde : Helmholtz k (total k d s) (exterior D)
  trace : ContinuousOn (total k d s) Dᶜ
  wall : ∀ x ∈ frontier D, total k d s x = 0
  outgoing : Sommerfeld k s
  far : FarExpansion k s F

def UniqueAt (k : ℝ) (d : ℂ) : Prop :=
  ∀ (D E : Set ℂ) (s t F G : Field), Admissible D → Admissible E →
  Solution k d D s F → Solution k d E t G → SameData F G → D = E

def TS_FPW2D_v1 : Prop := ∀ k : ℝ, 0 < k → ∀ d : ℂ, ‖d‖ = 1 → UniqueAt k d

/-- The central walls genuinely differ, with a nonempty finite common
family of disjoint round disks outside both. -/
def SharedGeometry (D E : Set ℂ) : Prop :=
  ∃ (H O B : Set ℂ), Jordan H ∧ Jordan O ∧ closure H ⊆ O ∧
    (∃ x ∈ O, x ∉ closure H) ∧ D = H ∪ B ∧ E = O ∪ B ∧
    Disjoint (closure B) (closure O) ∧
    ∃ (n : ℕ) (c : Fin n → ℂ) (r : Fin n → ℝ), 0 < n ∧ (∀ i, 0 < r i) ∧
      B = ⋃ i, Metric.ball (c i) (r i) ∧
      (∀ i j, i ≠ j → Disjoint (Metric.closedBall (c i) (r i)) (Metric.closedBall (c j) (r j)))

theorem SharedGeometry.distinct {D E : Set ℂ} (h : SharedGeometry D E) :
    D.Nonempty ∧ E.Nonempty ∧ closure D ⊂ closure E := by
  obtain ⟨H,O,B,hH,hO,hsub,⟨x,hx,hx'⟩,rfl,rfl,hsep,_⟩ := h
  refine ⟨hH.2.1.1.mono subset_union_left, hO.2.1.1.mono subset_union_left, ?_⟩
  have h : H ∪ B ⊆ O ∪ B := union_subset_union_left _ (subset_closure.trans hsub)
  refine (ssubset_iff_of_subset (closure_mono h)).mpr ⟨x,subset_closure (Or.inl hx),?_⟩
  rw [closure_union]
  exact fun h' => h'.elim hx' fun hb => disjoint_left.mp hsep hb (subset_closure hx)

/-- The same physical solution on the entire smaller exterior suffices. -/
def NestedCollision (k : ℝ) (d : ℂ) : Prop :=
  ∃ (D E : Set ℂ) (s F : Field), Admissible D ∧ Admissible E ∧
    D ⊂ E ∧ Solution k d D s F ∧ Solution k d E s F ∧ SharedGeometry D E

def AllParameterCounterexamples : Prop :=
  ∀ k : ℝ, 0 < k → ∀ d : ℂ, ‖d‖ = 1 → NestedCollision k d

theorem Solution.enlarge {k : ℝ} {d : ℂ} {D E : Set ℂ} {s F : Field}
    (h : Solution k d D s F) (hDE : D ⊆ E)
    (hzero : ∀ x ∈ frontier E, total k d s x = 0) : Solution k d E s F := by
  refine ⟨?_, h.trace.mono (compl_subset_compl.mpr hDE), hzero, h.outgoing, h.far⟩
  exact ⟨h.pde.1.mono (exterior_anti hDE), fun x hx => h.pde.2 x (exterior_anti hDE hx)⟩

theorem NestedCollision.refutes {k : ℝ} {d : ℂ} (h : NestedCollision k d) :
    ¬ UniqueAt k d := by
  obtain ⟨D, E, s, F, hD, hE, hDE, h₁, h₂, _⟩ := h
  intro hu
  have heq := hu D E s s F F hD hE h₁ h₂ (fun _ _ => rfl)
  exact hDE.2 heq.ge

theorem AllParameterCounterexamples.refutes (h : AllParameterCounterexamples) :
    ¬ TS_FPW2D_v1 := by
  intro hu
  exact (h 1 one_pos 1 (norm_one : ‖(1 : ℂ)‖ = 1)).refutes
    (hu 1 one_pos 1 (norm_one : ‖(1 : ℂ)‖ = 1))

end FPW
