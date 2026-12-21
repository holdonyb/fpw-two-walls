import FPW.CenterSolveRotation
import FPW.WallProblemCenter
import FPW.WallDirections

/-!
# A collision for each prescribed frequency and each prescribed incident direction

The response used below is the actual inverse of the two-layer trace
operator near the central circle. No inverse or matching hypotheses are
left as parameters. The regular input used for this step is local. The
final common scattering solution is driven by the unit plane wave.
-/

noncomputable section
namespace FPW
open CenterParameters

/-- Two different finite obstacles give the same full complex far field,
with the very same incident plane wave and outgoing field. -/
theorem counterexamples : AllParameterCounterexamples := by
  have hD : b < 4*A := by linarith only [hb,h2bA]
  have haD : a < 4*A := hab.trans hD
  exact center_reduction (WallObservation.density (4*A) hs)
    (WallObservation.density_analytic haD hs)
    (CenterRotation.eventually_inner_zero haD hL.le hs)
    (CenterRotation.eventually_ρ_rotate haD hL.le hs)
    (WallObservation.solution_zero hD hs)
    (WallObservation.directions hD hs)

/-- The two nonempty obstacles even have different closures. They meet
the prescribed analytic regularity, share a finite nonempty family of
round components, and differ in only one nested central component. -/
theorem physical_counterexamples (k : ℝ) (hk : 0 < k) (d : ℂ) (hd : ‖d‖ = 1) :
    ∃ (D E : Set ℂ) (s F : Field), Admissible D ∧ Admissible E ∧
      D.Nonempty ∧ E.Nonempty ∧ D ⊂ E ∧ closure D ⊂ closure E ∧
      SharedGeometry D E ∧ Solution k d D s F ∧ Solution k d E s F ∧ SameData F F := by
  obtain ⟨D,E,s,F,hD,hE,hDE,hs,ht,hc⟩ := counterexamples k hk d hd
  obtain ⟨hd',he',hc'⟩ := hc.distinct
  exact ⟨D,E,s,F,hD,hE,hd',he',hDE,hc',hc,hs,ht,fun _ _ => rfl⟩

/-- The fixed-data forward relation fails to be injective at each parameter. -/
theorem nonunique_at {k : ℝ} (hk : 0 < k) {d : ℂ} (hd : ‖d‖ = 1) :
    ¬ UniqueAt k d :=
  (counterexamples k hk d hd).refutes

/-- Negation of the original whole-class statement. -/
theorem refutation : ¬ TS_FPW2D_v1 := counterexamples.refutes

end FPW
