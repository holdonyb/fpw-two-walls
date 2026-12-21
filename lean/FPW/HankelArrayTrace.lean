import FPW.HankelArrayInverse
import FPW.FocusScattering
import FPW.BoundarySampling

/-!
# Verification of the array boundary equation

The abstract trace space is a space of equivalence classes. This module
identifies its values almost everywhere with the actual angular layer
potentials, keeping all diagonal and off-diagonal terms.
-/

open MeasureTheory Filter Complex
open scoped Real Topology

noncomputable section
namespace FPW.HankelArray

open CircleSelf

variable {M : ℝ} {N : ℕ}

def arrayField (M : ℝ) (p : Densities N) : Field :=
  focusLayerSum physicalH0 M (fun i ↦ density (p i))

private theorem trace_constant (c : ℂ) :
    trace (c, 0) =ᵐ[logCircleMeasure] (fun _ ↦ c) := by
  filter_upwards [Lp.coeFn_zero ℂ 2 logCircleMeasure] with t ht
  change c + (0 : LogCircleL2) t = _
  rw [ht, Pi.zero_apply, add_zero]

private theorem trace_sum (u : Fin N → Trace) (s : Finset (Fin N)) :
    trace (∑ j ∈ s, u j) =ᵐ[logCircleMeasure] fun t ↦ ∑ j ∈ s, trace (u j) t := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact trace_constant 0
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    filter_upwards [ih, CrossDisk.trace_add_ae (u j) (∑ k ∈ s, u k)] with t ht ht'
    exact ht'.trans (by rw [ht])

private def rowTerm (h : Ready M N) (p : Densities N) (i j : Fin N) : Trace :=
  (if i = j then diagonal h.good p i else 0) + entry i j (p j) + CrossDisk.R M i j (p j)

private theorem rowTerm_eq (h : Ready M N) (p : Densities N) (i : Fin N) :
    (∑ j, rowTerm h p i j) = (diagonal h.good p + offDiagonal M N p) i := by
  change _ = diagonal h.good p i + (interaction N p i + remainder M N p i)
  rw [interaction, remainder, blocks_apply, blocks_apply]
  simp only [rowTerm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    add_assoc]

private theorem rowTerm_ae (h : Ready M N) (p : Densities N) (i j : Fin N) :
    trace (rowTerm h p i j) =ᵐ[logCircleMeasure] fun t ↦
      layerField logCircleMeasure (samplePoint M j) (density (p j)) physicalH0
        (samplePoint M i t) := by
  by_cases hij : i = j
  · subst j
    have hs := scaledEquiv_boundary_ae scale scale_ne (h.good i) (ringCenter i) (p i)
    have he : (fun r ↦ scale * Hankel.raw r) = physicalH0 := funext scale_raw
    rw [he] at hs
    have hw : rowTerm h p i i = scaledEquiv scale scale_ne (h.good i) (p i) := by
      simp [rowTerm, entry_apply, coeff, CrossDisk.R_self, diagonal_apply]
    rw [hw]
    exact hs
  · rw [rowTerm, if_neg hij, zero_add, entry_apply, coeff, if_neg hij]
    let c := physicalH0 ‖ringCenter i - ringCenter j‖ * (p j).1
    filter_upwards [CrossDisk.trace_add_ae (c, 0) (CrossDisk.R M i j (p j)),
      trace_constant c, CrossDisk.R_ae h.pos h.small hij (p j)] with t ht hc hcross
    rw [ht, hc, hcross]
    change c + (_ - c) = _
    rw [add_sub_cancel]
    apply integral_congr_ae
    exact Eventually.of_forall fun _ ↦ mul_comm _ _

theorem array_trace_ae (h : Ready M N) (p : Densities N) (i : Fin N) :
    trace ((diagonal h.good p + offDiagonal M N p) i) =ᵐ[logCircleMeasure]
      fun t ↦ arrayField M p (samplePoint M i t) := by
  rw [← rowTerm_eq h p i]
  have hall := (ae_all_iff.mpr (rowTerm_ae h p i))
  filter_upwards [trace_sum (rowTerm h p i) Finset.univ, hall] with t ht ht'
  rw [ht]
  exact Finset.sum_congr rfl (fun j _ ↦ ht' j)

theorem response_trace_ae (h : Ready M N) (y : Traces N) (i : Fin N) :
    (fun t ↦ arrayField M (response M N y) (samplePoint M i t)) =ᵐ[logCircleMeasure]
      fun t ↦ -trace (y i) t := by
  have hh := array_trace_ae h (response M N y) i
  rw [response_eq h y] at hh
  apply hh.symm.trans
  have ht := CrossDisk.trace_add_ae (-(y i)) (y i)
  rw [neg_add_cancel] at ht
  have hz : trace 0 =ᵐ[logCircleMeasure] (fun _ ↦ 0) := trace_constant 0
  filter_upwards [ht, hz] with t he he'
  exact eq_neg_of_add_eq_zero_left (he.symm.trans he')

theorem sample_field_zero_ae (h : Ready M N) {f : Field} {B : ℝ}
    (s : SampleBound M N f B) (i : Fin N) :
    ∀ᵐ t ∂logCircleMeasure,
      f (samplePoint M i t) + arrayField M (response M N s.tr) (samplePoint M i t) = 0 := by
  filter_upwards [s.tr_ae i, response_trace_ae h s.tr i] with t ht ht'
  rw [ht', ht, add_neg_cancel]

end FPW.HankelArray
