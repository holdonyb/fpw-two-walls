import FPW.Expanded
import FPW.Difference
import FPW.FluxLimit
import FPW.FluxGlobal

/-!
# Well-defined complex data and failure of injectivity

The integral argument applies to any admissible obstacle and any two
classical exterior solutions in the contract. It uses no normal trace
on the boundary. Only the far-field values on the unit circle matter.
-/
noncomputable section
namespace FPW

open Set Filter

/-- Independence of the angular data from the choice of a direct solution. -/
theorem Solution.sameData {k : ℝ} {d : ℂ} {D : Set ℂ} {s t F G : Field}
    (hk : 0 < k) (hD : Admissible D) (hs : Solution k d D s F) (ht : Solution k d D t G) :
    SameData F G := by
  have hc := Flow.diff_continuous hD hs ht
  have hp := Flow.diff_pde hs ht
  have hz : ∀ e : ℂ, ‖e‖ = 1 → (F-G) e = 0 := by
    apply Flow.zero_pattern_of_radial hk hc (Flow.diff_far hD hs ht) (Flow.diff_rad hD hs ht)
    obtain ⟨T,hT,hout⟩ := hD.protected
    filter_upwards [eventually_ge_atTop T] with R hR
    have hr := hT.trans_le hR
    exact Flow.flux_zero (exterior_open D) hc (Flow.diff_zero hD hs ht) hp
      (Flow.radial_C1 R) (Flow.radial_compact hr)
      (fun x hx => hout x (hR.trans (Flow.radial_grad_tsupport hr hx).1)) (Flow.radial_nonneg R)
  exact fun e he => sub_eq_zero.mp (hz e he)

/-- The counterexample works for all choices of solutions on both sides. -/
theorem robust_counterexamples (k : ℝ) (hk : 0 < k) (d : ℂ) (hd : ‖d‖ = 1) :
    ∃ (D E : Set ℂ) (s F : Field), Admissible D ∧ Admissible E ∧
      D.Nonempty ∧ E.Nonempty ∧ D ⊂ E ∧ closure D ⊂ closure E ∧
      SharedGeometry D E ∧ Solution k d D s F ∧ Solution k d E s F ∧
      ∀ (u v A B : Field), Solution k d D u A → Solution k d E v B → SameData A B := by
  obtain ⟨D,E,s,F,hD,hE,hn,hm,hDE,hcl,hc,hs,ht,_⟩ := physical_counterexamples k hk d hd
  refine ⟨D,E,s,F,hD,hE,hn,hm,hDE,hcl,hc,hs,ht,?_⟩
  intro u v A B hu hv e he
  exact (Solution.sameData hk hD hu hs e he).trans (Solution.sameData hk hE ht hv e he)

/-- A domain of the forward map that requires no general existence theorem.
The witnesses proved below are in this domain. -/
def Realizable (k : ℝ) (d : ℂ) (D : Set ℂ) : Prop :=
  Admissible D ∧ ∃ s F : Field, Solution k d D s F

abbrev Observation := {e : ℂ // ‖e‖ = 1}

/-- The measured complex amplitude. Its values are independent of both
choices for k > 0 by `farFieldMap_eq`. -/
def farFieldMap (k : ℝ) (d : ℂ) (D : {D : Set ℂ // Realizable k d D}) :
    Observation → ℂ :=
  fun e => D.property.2.choose_spec.choose e.val

theorem farFieldMap_eq {k : ℝ} {d : ℂ} {s F : Field} (hk : 0 < k)
    (D : {D : Set ℂ // Realizable k d D}) (h : Solution k d D.val s F) :
    farFieldMap k d D = fun e => F e.val := by
  funext e
  exact Solution.sameData hk D.property.1 D.property.2.choose_spec.choose_spec h e.val e.property

/-- Even restricted to admissible obstacles with a genuine solution,
the single-incidence map into the full complex angular data fails to
be injective at every allowed parameter. -/
theorem farFieldMap_not_injective {k : ℝ} (hk : 0 < k) {d : ℂ} (hd : ‖d‖ = 1) :
    ¬ Function.Injective (farFieldMap k d) := by
  obtain ⟨D,E,s,F,hD,hE,hDE,hs,ht,_⟩ := counterexamples k hk d hd
  let X : {D : Set ℂ // Realizable k d D} := ⟨D,hD,s,F,hs⟩
  let Y : {D : Set ℂ // Realizable k d D} := ⟨E,hE,s,F,ht⟩
  intro hi
  have hXY : X = Y := hi ((farFieldMap_eq hk X hs).trans (farFieldMap_eq hk Y ht).symm)
  exact hDE.2 (show D = E from congrArg Subtype.val hXY).ge

/-- A solver on the full class cannot evade the same pair of
witnesses by making different choices of direct solutions. Only
agreement on observations for realized solutions is required. -/
theorem no_injective_solver {k : ℝ} (hk : 0 < k) {d : ℂ} (hd : ‖d‖ = 1)
    (predict : Set ℂ → Observation → ℂ)
    (agrees : ∀ (D : Set ℂ) (s F : Field), Admissible D → Solution k d D s F →
      ∀ e : Observation, predict D e = F e.val) :
    ∃ D E : Set ℂ, Admissible D ∧ Admissible E ∧ SharedGeometry D E ∧
      D ⊂ E ∧ closure D ⊂ closure E ∧ predict D = predict E := by
  obtain ⟨D,E,s,F,hD,hE,hDE,hs,ht,hc⟩ := counterexamples k hk d hd
  refine ⟨D,E,hD,hE,hc,hDE,hc.distinct.2.2,?_⟩
  exact funext fun e => (agrees D s F hD hs e).trans (agrees E s F hE ht e).symm

end FPW
end
