import FPW.HankelMoments

/-!
# A globally defined outgoing solution of the order-zero radial equation

The raw solution has a real positive far-field amplitude. Its logarithmic
coefficient at the origin will fix the final normalization.
-/

open Filter Complex
open scoped Real Topology

noncomputable section
namespace FPW.Hankel

def wave (r : ℝ) : ℂ := Complex.exp (r * I)

def raw (r : ℝ) : ℂ := wave r * moment 0 r

def rawD (r : ℝ) : ℂ := wave r * (I * moment 0 r - moment 1 r)

def rawDD (r : ℝ) : ℂ := wave r *
  (I * (I * moment 0 r - moment 1 r) + (I * (-moment 1 r) + moment 2 r))

theorem wave_norm (r : ℝ) : ‖wave r‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem wave_hasDerivAt (r : ℝ) : HasDerivAt wave (wave r * I) r := by
  unfold wave
  simpa using (((hasDerivAt_id' r).ofReal_comp.mul_const I).cexp)

theorem raw_hasDerivAt {r : ℝ} (hr : 0 < r) : HasDerivAt raw (rawD r) r := by
  unfold raw rawD
  convert! (wave_hasDerivAt r).mul (moment_hasDerivAt 0 hr) using 1
  ring

theorem rawD_hasDerivAt {r : ℝ} (hr : 0 < r) : HasDerivAt rawD (rawDD r) r := by
  unfold rawD rawDD
  convert! (wave_hasDerivAt r).mul
    (((moment_hasDerivAt 0 hr).const_mul I).sub (moment_hasDerivAt 1 hr)) using 1
  rw [Pi.sub_apply]
  ring

theorem raw_ode {r : ℝ} (hr : 0 < r) :
    (r : ℂ) * rawDD r + rawD r + r * raw r = 0 := by
  calc
    _ = wave r * (I * (moment 0 r + (I - 2 * r) * moment 1 r +
        (-I * r) * moment 2 r) + (I ^ 2 + 1) *
        (r * moment 0 r - moment 1 r + r * moment 2 r)) := by
      unfold raw rawD rawDD
      ring
    _ = 0 := by rw [moment_identity hr, Complex.I_sq]; ring

theorem raw_norm {r : ℝ} (hr : 0 < r) :
    ‖raw r‖ ≤ Real.sqrt π / Real.sqrt r := by
  rw [raw, norm_mul, wave_norm, one_mul]
  exact moment_zero_le hr

theorem raw_far {r : ℝ} (hr : 0 < r) :
    ‖raw r - wave r * ((Real.sqrt π / Real.sqrt r : ℝ) : ℂ)‖ ≤
      (Real.sqrt π / Real.sqrt r) / (8 * r) := by
  rw [raw, ← mul_sub, norm_mul, wave_norm, one_mul]
  exact moment_zero_error hr

theorem raw_radiation {r : ℝ} (hr : 0 < r) :
    ‖rawD r - I * raw r‖ ≤ (Real.sqrt π / Real.sqrt r) / (2 * r) := by
  rw [show rawD r - I * raw r = -(wave r * moment 1 r) by unfold rawD raw; ring,
    norm_neg, norm_mul, wave_norm, one_mul]
  exact moment_one_le hr

theorem rawD_norm {r : ℝ} (hr : 0 < r) :
    ‖rawD r‖ ≤ Real.sqrt π / Real.sqrt r + (Real.sqrt π / Real.sqrt r) / (2 * r) := by
  rw [rawD, norm_mul, wave_norm, one_mul]
  apply (norm_sub_le _ _).trans
  rw [norm_mul, Complex.norm_I, one_mul]
  exact add_le_add (moment_zero_le hr) (moment_one_le hr)

end FPW.Hankel
