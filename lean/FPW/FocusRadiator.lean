import FPW.FocusResponse
import FPW.CenterSampling
import FPW.Geometry

/-!
# Physical radiation and the observation ball

The entire finite ring is kept as a sum of circle layers, including the
angular part with zero mean. Its far field and its restriction to the
observation ball are obtained from this one sum.
-/

noncomputable section
namespace FPW

open Finset MeasureTheory Filter HankelArray
open scoped Real Topology

variable {M A : ℝ} {N : ℕ}

/-- The observation region stays inside the true exterior by a unit margin. -/
theorem FocusSeparation.ball_subset (hs : FocusSeparation M A N) (hA : 0 ≤ A) :
    Metric.ball (0 : ℂ) (A + 1) ⊆ exterior (microArray M N) := by
  have hR : 4 < ringRadius N := by linarith [hs.large]
  have ho : closure (microArray M N) ⊆ {x : ℂ | A + 1 ≤ ‖x‖} := by
    apply closure_minimal _ (isClosed_le continuous_const continuous_norm)
    intro x hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
    have hj' := (hs.small j).trans_lt (one_div_lt_one_div_of_lt (by norm_num) hR)
    exact microClosedDisk_outside (by linarith [hs.large]) hj' (Metric.ball_subset_closedBall hj)
  intro x hx hx'
  have h : ‖x‖ < A + 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hx
  exact h.not_ge (ho hx')

theorem FocusSeparation.closedBall_subset (hs : FocusSeparation M A N) (hA : 0 ≤ A) :
    Metric.closedBall (0 : ℂ) A ⊆ exterior (microArray M N) :=
  (Metric.closedBall_subset_ball (by linarith : A < A + 1)).trans (hs.ball_subset hA)

def focusDensityFar (M : ℝ) (p : Densities N) (e : ℂ) : ℂ :=
  ∑ j, layerFar logCircleMeasure (diskSource (ringCenter j) (microRadius M j))
    (CircleSelf.density (p j)) physicalGamma e

theorem focusDensityField_radiator (M : ℝ) (p : Densities N) :
    Radiator 1 (microArray M N) (focusDensityField M p) (focusDensityFar M p) :=
  physicalH0_disk_radiator_sum ringCenter (microRadius_pos M)
    (fun j => CircleSelf.density_memLp (p j))

theorem focusDensityField_continuous (M : ℝ) (p : Densities N) :
    Continuous (focusDensityField M p) := by
  unfold focusDensityField focusLayerSum
  exact continuous_finsetSum _ fun j _ =>
    physicalH0_disk_continuous _ (microRadius_pos M j) (CircleSelf.density_memLp (p j))

theorem focusDensityField_helmholtz (hs : FocusSeparation M A N) (hA : 0 ≤ A)
    (p : Densities N) :
    Helmholtz 1 (focusDensityField M p) (Metric.ball (0 : ℂ) (A + 1)) :=
  (focusDensityField_radiator M p).pde.mono (hs.ball_subset hA)

/-- The singular kernel still lies in L² on every circle at a wall point. -/
theorem focus_circle_integrable_all (M : ℝ) (X : ℂ)
    (p : CircleSelf.Density) (j : Fin N) :
    Integrable (fun t => CircleSelf.density p t * focusDiskKernel physicalH0 M j X t)
      logCircleMeasure :=
  (CircleSelf.density_memLp p).integrable_mul
    ((hankel0_disk_memLp X (ringCenter j) (microRadius_pos M j)).const_mul hankelLogFactor)

theorem focusDensityField_add_all (M : ℝ) (X : ℂ) (p q : Densities N) :
    focusDensityField M (p + q) X = focusDensityField M p X + focusDensityField M q X := by
  unfold focusDensityField focusLayerSum
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  change (∫ t, CircleSelf.density (p j + q j) t * focusDiskKernel physicalH0 M j X t
    ∂logCircleMeasure) =
    (∫ t, CircleSelf.density (p j) t * focusDiskKernel physicalH0 M j X t ∂logCircleMeasure) +
      ∫ t, CircleSelf.density (q j) t * focusDiskKernel physicalH0 M j X t ∂logCircleMeasure
  rw [← integral_add (focus_circle_integrable_all M X (p j) j)
    (focus_circle_integrable_all M X (q j) j)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add (p j).2.val (q j).2.val] with t ht
  have he : CircleSelf.density (p j + q j) t =
      CircleSelf.density (p j) t + CircleSelf.density (q j) t := by
    change (p j).1 + (q j).1 + ((p j).2.val + (q j).2.val) t =
      ((p j).1 + (p j).2.val t) + ((q j).1 + (q j).2.val t)
    rw [ht, Pi.add_apply]
    abel
  rw [he, add_mul]

/-- The field-valued map is linear on the full plane, including the walls. -/
def focusDensityMap (M : ℝ) (N : ℕ) : Densities N →ₗ[ℂ] Field where
  toFun := focusDensityField M
  map_add' p q := funext fun X => focusDensityField_add_all M X p q
  map_smul' c p := funext fun X => focusDensityField_smul M X c p

@[simp] theorem focusDensityMap_apply (M : ℝ) (p : Densities N) :
    focusDensityMap M N p = focusDensityField M p := rfl

end FPW
