import FPW.HankelBeta
import FPW.LogCircle

/-!
# Physical normalization of the outgoing cylindrical kernel

The coefficient 2i/π is the same one used for the self-interaction of the
nonconstant angular modes. The leading outgoing coefficient follows from
the Gaussian integral, including its phase.
-/

open Filter Complex
open scoped Real Topology

noncomputable section
namespace FPW

def physicalH0 (r : ℝ) : ℂ := hankelLogFactor * hankel0 r
def physicalH0D (r : ℝ) : ℂ := hankelLogFactor * hankel0D r
def physicalH0DD (r : ℝ) : ℂ := hankelLogFactor * hankel0DD r
def physicalGamma : ℂ := hankelLogFactor * hankelGamma

theorem physicalScale_eq : hankelLogFactor / Hankel.beta = (1 - I) / (π : ℂ) := by
  rw [div_eq_iff Hankel.beta_ne, Hankel.beta_eq, hankelLogFactor]
  calc
    _ = (-1 + 2 * I - I ^ 2) / (π : ℂ) := by rw [Complex.I_sq]; ring
    _ = _ := by ring

theorem physicalH0_eq_raw (r : ℝ) :
    physicalH0 r = ((1 - I) / (π : ℂ)) * Hankel.raw r := by
  rw [physicalH0, hankel0, ← physicalScale_eq]
  ring

theorem physicalGamma_eq : physicalGamma = (1 - I) / (Real.sqrt π : ℂ) := by
  have hs : (Real.sqrt π : ℂ) ^ 2 = (π : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  have hn := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  calc
    _ = (hankelLogFactor / Hankel.beta) * (Real.sqrt π : ℂ) := by
      unfold physicalGamma hankelGamma
      ring
    _ = _ := by rw [physicalScale_eq, ← hs]; field_simp

theorem physicalGamma_ne : physicalGamma ≠ 0 := mul_ne_zero hankelLogFactor_ne hankelGamma_ne

theorem hasDerivAt_physicalH0 {r : ℝ} (hr : 0 < r) :
    HasDerivAt physicalH0 (physicalH0D r) r :=
  (hasDerivAt_hankel0 hr).const_mul _

theorem hasDerivAt_physicalH0D {r : ℝ} (hr : 0 < r) :
    HasDerivAt physicalH0D (physicalH0DD r) r :=
  (hasDerivAt_hankel0D hr).const_mul _

theorem physicalH0_ode {r : ℝ} (hr : 0 < r) :
    (r : ℂ) * physicalH0DD r + physicalH0D r + r * physicalH0 r = 0 := by
  calc
    _ = hankelLogFactor * (r * hankel0DD r + hankel0D r + r * hankel0 r) := by
      unfold physicalH0DD physicalH0D physicalH0
      ring
    _ = 0 := by rw [hankel0_ode hr, mul_zero]

theorem physicalH0_wronskian {r : ℝ} (hr : 0 < r) :
    (r : ℂ) * ((besselJ0 r : ℂ) * physicalH0D r + (besselJ1 r : ℂ) * physicalH0 r) =
      hankelLogFactor := by
  calc
    _ = hankelLogFactor * (r * ((besselJ0 r : ℂ) * hankel0D r +
        (besselJ1 r : ℂ) * hankel0 r)) := by unfold physicalH0D physicalH0; ring
    _ = _ := by rw [hankel0_wronskian hr, mul_one]

theorem physicalH0_bound {r : ℝ} (hr : 0 < r) :
    ‖physicalH0 r‖ ≤ ‖physicalGamma‖ / Real.sqrt r := by
  rw [physicalH0, norm_mul, physicalGamma, norm_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hankel0_bound hr) (norm_nonneg _)

theorem physicalH0_far {r : ℝ} (hr : 0 < r) :
    ‖physicalH0 r - physicalGamma * Complex.exp (r * I) / (Real.sqrt r : ℂ)‖ ≤
      ‖physicalGamma‖ / (8 * r * Real.sqrt r) := by
  rw [physicalH0, physicalGamma, mul_assoc, mul_div_assoc, ← mul_sub, norm_mul,
    norm_mul, mul_div_assoc ‖hankelLogFactor‖]
  exact mul_le_mul_of_nonneg_left (hankel0_far hr) (norm_nonneg hankelLogFactor)

theorem physicalH0_radiation {r : ℝ} (hr : 0 < r) :
    ‖physicalH0D r - I * physicalH0 r‖ ≤ ‖physicalGamma‖ / (2 * r * Real.sqrt r) := by
  rw [physicalH0D, physicalH0, mul_left_comm I, ← mul_sub, norm_mul, physicalGamma,
    norm_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hankel0_radiation hr) (norm_nonneg _)

theorem physicalH0D_far {r : ℝ} (hr : 0 < r) :
    ‖physicalH0D r - I * (physicalGamma * Complex.exp (r * I) / (Real.sqrt r : ℂ))‖ ≤
      5 * ‖physicalGamma‖ / (8 * r * Real.sqrt r) := by
  rw [← dist_eq_norm]
  apply (dist_triangle _ (I * physicalH0 r) _).trans
  rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_I, one_mul]
  apply (add_le_add (physicalH0_radiation hr) (physicalH0_far hr)).trans
  exact le_of_eq (by ring)

theorem physicalH0_flux_limit :
    Tendsto (fun r : ℝ ↦ (r : ℂ) * physicalH0D r) (𝓝[>] 0) (𝓝 hankelLogFactor) := by
  have h := hankel0_flux_limit.const_mul hankelLogFactor
  rw [mul_one] at h
  exact h.congr' (Eventually.of_forall fun _ ↦ mul_left_comm _ _ _)

theorem physicalH0_near {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ‖physicalH0 r - hankelLogFactor * ((Real.log r : ℂ) + hankelConstant)‖ ≤
      ‖hankelLogFactor‖ * hankelLogBound * (r ^ 2 * (1 + |Real.log r|)) := by
  rw [physicalH0, ← mul_sub, ← sub_sub, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hankel0_near hr hr1) (norm_nonneg _)

theorem physicalH0D_near {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ‖physicalH0D r - hankelLogFactor / r‖ ≤
      ‖hankelLogFactor‖ * hankelLogBound * (r * (1 + |Real.log r|)) := by
  rw [physicalH0D, show hankelLogFactor / r = hankelLogFactor * (1 / r) by ring,
    ← mul_sub, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hankel0D_near hr hr1) (norm_nonneg _)

end FPW
