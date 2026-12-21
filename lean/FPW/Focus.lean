import FPW.RingGeometry
import FPW.Oscillation
import FPW.PlaneWave
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# PI525 (10)–(11), finite ring focusing

The slot weights and incident phases are the physical ones.  The vector E j
denotes the corresponding plane-wave kernel restricted to the observation
region.  The identities below work in any complex normed space, including L².
The estimates on the three angular means and the scattering remainder are
separate inputs.  The incident field is kept in the free background.
-/

noncomputable section

namespace FPW

open Filter Topology
open scoped Real

def ringPhase {N : ℕ} (j : Fin N) : ℝ :=
  ringRadius N * Real.cos (ringAngle j)

theorem ringCenter_re {N : ℕ} (j : Fin N) : (ringCenter j).re = ringPhase j := by
  rw [ringCenter, mul_comm Complex.I, Complex.exp_mul_I]
  simp [Complex.mul_re, ringPhase, Complex.cos_ofReal_re]

theorem planeWave_ringCenter {N : ℕ} (j : Fin N) :
    planeWave 1 1 (ringCenter j) = oscExp (ringPhase j) := by
  simp [planeWave, ringCenter_re, oscExp, mul_comm Complex.I]

/-- Scalar kernel corresponding to E j at a physical observation point X. -/
def focusKernel {N : ℕ} (j : Fin N) (X : ℂ) : ℂ :=
  planeWave 1 (-oscExp (ringAngle j)) X

theorem focusKernel_eq {N : ℕ} (j : Fin N) (X : ℂ) :
    focusKernel j X =
      oscExp (-(Real.cos (ringAngle j) * X.re + Real.sin (ringAngle j) * X.im)) := by
  have h : ((star (-oscExp (ringAngle j))) * X).re =
      -(Real.cos (ringAngle j) * X.re + Real.sin (ringAngle j) * X.im) := by
    simp [oscExp, Complex.exp_mul_I, Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    ring
  rw [focusKernel, planeWave, h, one_mul, oscExp, mul_comm Complex.I]

theorem focus_phase_split (θ t : ℝ) :
    ((2 + Real.cos (θ - t) : ℝ) : ℂ) * oscExp t =
      2 * oscExp t + 1 / 2 * oscExp θ + 1 / 2 * (oscExp (-θ) * oscExp (2 * t)) := by
  have hc : (Real.cos (θ - t) : ℂ) =
      (oscExp (θ - t) + oscExp (-(θ - t))) / 2 := by
    rw [Complex.ofReal_cos, oscExp, oscExp, Complex.ofReal_neg, ← Complex.two_cos]
    ring
  have h₁ : oscExp (θ - t) * oscExp t = oscExp θ := by
    rw [← oscExp_add, sub_add_cancel]
  have h₂ : oscExp (-(θ - t)) * oscExp t = oscExp (-θ) * oscExp (2 * t) := by
    rw [← oscExp_add, ← oscExp_add, show -(θ - t) + t = -θ + 2 * t by ring]
  rw [Complex.ofReal_add, Complex.ofReal_ofNat, hc]
  calc
    _ = 2 * oscExp t + 1 / 2 * (oscExp (θ - t) * oscExp t) +
        1 / 2 * (oscExp (-(θ - t)) * oscExp t) := by ring
    _ = _ := by rw [h₁, h₂]

theorem ringWeight_phase_split {N : ℕ} (j : Fin N) :
    (ringWeight j : ℂ) * planeWave 1 1 (ringCenter j) =
      2 * oscExp (ringPhase j) + 1 / 2 * oscExp (ringAngle j) +
        1 / 2 * (oscExp (-ringAngle j) * oscExp (2 * ringPhase j)) := by
  rw [planeWave_ringCenter]
  exact focus_phase_split (ringAngle j) (ringPhase j)

/-- The outgoing Hankel coefficient in (10). -/
def focusGamma : ℂ := (Real.sqrt (2 / π) : ℂ) * oscExp (-(π / 4))

def focusLambda (M : ℝ) (N : ℕ) : ℂ :=
  -((M : ℂ) * focusGamma * oscExp (ringRadius N)) / 2

def focusCoeff (M : ℝ) (N : ℕ) : ℂ :=
  -Complex.I * (M : ℂ) * focusGamma * oscExp (ringRadius N)

theorem norm_focusGamma : ‖focusGamma‖ = Real.sqrt (2 / π) := by
  rw [focusGamma, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), norm_oscExp, mul_one]

theorem norm_focusLambda {M : ℝ} (hM : 0 < M) (N : ℕ) :
    ‖focusLambda M N‖ = M * Real.sqrt (2 / π) / 2 := by
  rw [focusLambda, norm_div, norm_neg, norm_mul, norm_mul, Complex.norm_of_nonneg hM.le,
    norm_focusGamma, norm_oscExp, mul_one, Complex.norm_two]

theorem focusLambda_ne_zero {M : ℝ} (hM : 0 < M) (N : ℕ) : focusLambda M N ≠ 0 := by
  apply norm_pos_iff.mp
  rw [norm_focusLambda hM]
  positivity

theorem norm_focusLambda_inv {M : ℝ} (hM : 0 < M) (N : ℕ) :
    ‖(focusLambda M N)⁻¹‖ = 2 / (M * Real.sqrt (2 / π)) := by
  rw [norm_inv, norm_focusLambda hM, inv_div]

theorem focus_normalizing_phase {M : ℝ} (hM : 0 < M) (N : ℕ) :
    (focusLambda M N)⁻¹ * focusCoeff M N = 2 * Complex.I := by
  have h : focusCoeff M N = focusLambda M N * (2 * Complex.I) := by
    unfold focusLambda focusCoeff
    ring
  rw [h, ← mul_assoc, inv_mul_cancel₀ (focusLambda_ne_zero hM N), one_mul]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

def focusMean {N : ℕ} (w : Fin N → ℂ) (E : Fin N → V) : V :=
  (N : ℂ)⁻¹ • ∑ j, w j • E j

def focusWeighted {N : ℕ} (E : Fin N → V) : V :=
  focusMean (fun j => (ringWeight j : ℂ) * planeWave 1 1 (ringCenter j)) E

def focusFastOne {N : ℕ} (E : Fin N → V) : V :=
  focusMean (fun j => oscExp (ringPhase j)) E

def focusFastTwo {N : ℕ} (E : Fin N → V) : V :=
  focusMean (fun j => oscExp (-ringAngle j) * oscExp (2 * ringPhase j)) E

def focusSlow {N : ℕ} (E : Fin N → V) : V :=
  focusMean (fun j => oscExp (ringAngle j)) E

theorem focusWeighted_split {N : ℕ} (E : Fin N → V) :
    focusWeighted E = (2 : ℂ) • focusFastOne E + (1 / 2 : ℂ) • focusSlow E +
      (1 / 2 : ℂ) • focusFastTwo E := by
  unfold focusWeighted focusFastOne focusSlow focusFastTwo focusMean
  simp only [ringWeight_phase_split, add_smul, mul_smul, Finset.sum_add_distrib,
    ← Finset.smul_sum, smul_add]
  simp only [smul_comm ((N : ℂ)⁻¹) (2 : ℂ), smul_comm ((N : ℂ)⁻¹) (1 / 2 : ℂ)]

/-- The leading scattered field in (10). -/
def focusLead (M : ℝ) {N : ℕ} (E : Fin N → V) : V :=
  focusCoeff M N • focusWeighted E

/-- The actual free field in (11), where k is the array response to p. -/
def focusFree (M : ℝ) (N : ℕ) (p k : V) : V :=
  (focusLambda M N)⁻¹ • (p + k)

theorem focusLead_demod {M : ℝ} (hM : 0 < M) {N : ℕ} (E : Fin N → V) :
    (focusLambda M N)⁻¹ • focusLead M E =
      (4 * Complex.I) • focusFastOne E + Complex.I • focusSlow E +
        Complex.I • focusFastTwo E := by
  rw [focusLead, smul_smul, focus_normalizing_phase hM, focusWeighted_split,
    smul_add, smul_add, smul_smul, smul_smul, smul_smul,
    show 2 * Complex.I * 2 = 4 * Complex.I by ring,
    show 2 * Complex.I * (1 / 2) = Complex.I by ring]

theorem focus_demod_sub {M : ℝ} (hM : 0 < M) {N : ℕ} (E : Fin N → V) (k v₀ : V) :
    (focusLambda M N)⁻¹ • k - v₀ =
      (focusLambda M N)⁻¹ • (k - focusLead M E) +
      (4 * Complex.I) • focusFastOne E +
      Complex.I • (focusSlow E - (-Complex.I) • v₀) +
      Complex.I • focusFastTwo E := by
  have hi : Complex.I * -Complex.I = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
  rw [smul_sub, smul_sub, smul_smul, hi, one_smul, focusLead_demod hM]
  abel

theorem focusFree_sub {M : ℝ} (hM : 0 < M) {N : ℕ} (E : Fin N → V) (p k v₀ : V) :
    focusFree M N p k - v₀ =
      (focusLambda M N)⁻¹ • p +
      ((focusLambda M N)⁻¹ • (k - focusLead M E) +
        (4 * Complex.I) • focusFastOne E +
        Complex.I • (focusSlow E - (-Complex.I) • v₀) +
        Complex.I • focusFastTwo E) := by
  rw [focusFree, smul_add, add_sub_assoc, focus_demod_sub hM E]

/-- Unnormalized errors are measured before the angular decomposition.
Only the scattering remainder incurs the factor 1 / |λ|. -/
def focusDefect (M : ℝ) {N : ℕ} (E : Fin N → V) (k v₀ : V) : ℝ :=
  2 / (M * Real.sqrt (2 / π)) * ‖k - focusLead M E‖ +
    4 * ‖focusFastOne E‖ + ‖focusSlow E - (-Complex.I) • v₀‖ + ‖focusFastTwo E‖

def focusIncidentConstant (p : V) : ℝ := 2 * ‖p‖ / Real.sqrt (2 / π)

omit [NormedSpace ℂ V] in
private theorem focus_norm_four_le (a b c d : V) :
    ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
  linarith only [norm_add_le a b, norm_add_le (a + b) c, norm_add_le (a + b + c) d]

theorem focus_demod_dist_le {M : ℝ} (hM : 0 < M) {N : ℕ} (E : Fin N → V) (k v₀ : V) :
    dist ((focusLambda M N)⁻¹ • k) v₀ ≤ focusDefect M E k v₀ := by
  rw [dist_eq_norm, focus_demod_sub hM E]
  refine (focus_norm_four_le _ _ _ _).trans ?_
  simp only [focusDefect, norm_smul, norm_focusLambda_inv hM, norm_mul, Complex.norm_ofNat,
    Complex.norm_I, mul_one, one_mul, le_refl]

theorem focusFree_dist_abs_sub_le {M : ℝ} (hM : 0 < M) {N : ℕ} (E : Fin N → V) (p k v₀ : V) :
    |dist (focusFree M N p k) v₀ - focusIncidentConstant p / M| ≤ focusDefect M E k v₀ := by
  have hi : dist ((focusLambda M N)⁻¹ • k) (focusFree M N p k) = focusIncidentConstant p / M := by
    rw [dist_comm, focusFree, smul_add, dist_eq_norm, add_sub_cancel_right, norm_smul,
      norm_focusLambda_inv hM, focusIncidentConstant]
    ring
  rw [← hi, dist_comm (focusFree M N p k) v₀]
  refine (abs_dist_sub_le _ _ _).trans ?_
  rw [dist_comm]
  exact focus_demod_dist_le hM E k v₀

theorem focusFree_dist_le {M : ℝ} (hM : 0 < M) {N : ℕ} (E : Fin N → V) (p k v₀ : V) :
    dist (focusFree M N p k) v₀ ≤ focusIncidentConstant p / M + focusDefect M E k v₀ := by
  linarith only [(abs_le.mp (focusFree_dist_abs_sub_le hM E p k v₀)).2]

section Limits

variable {E : (N : ℕ) → Fin N → V} {k : ℕ → V} {v₀ : V} {M : ℝ}

/-- The three angular means can be estimated separately.  The slow mean
has limit -i v₀, so the positive i in the demodulation recovers +v₀. -/
theorem focusDefect_tendsto_zero
    (hR : Tendsto (fun N => k N - focusLead M (E N)) atTop (𝓝 0))
    (h₁ : Tendsto (fun N => focusFastOne (E N)) atTop (𝓝 0))
    (h₀ : Tendsto (fun N => focusSlow (E N)) atTop (𝓝 ((-Complex.I) • v₀)))
    (h₂ : Tendsto (fun N => focusFastTwo (E N)) atTop (𝓝 0)) :
    Tendsto (fun N => focusDefect M (E N) (k N) v₀) atTop (𝓝 0) := by
  simpa only [focusDefect, norm_zero, sub_self, mul_zero, add_zero] using
    ((((hR.norm.const_mul (2 / (M * Real.sqrt (2 / π)))).add
      (h₁.norm.const_mul 4)).add (h₀.sub_const ((-Complex.I) • v₀)).norm).add h₂.norm)

/-- For fixed M it is the normalized scattered field that converges to v₀. -/
theorem focus_demod_tendsto (hM : 0 < M)
    (hR : Tendsto (fun N => k N - focusLead M (E N)) atTop (𝓝 0))
    (h₁ : Tendsto (fun N => focusFastOne (E N)) atTop (𝓝 0))
    (h₀ : Tendsto (fun N => focusSlow (E N)) atTop (𝓝 ((-Complex.I) • v₀)))
    (h₂ : Tendsto (fun N => focusFastTwo (E N)) atTop (𝓝 0)) :
    Tendsto (fun N => (focusLambda M N)⁻¹ • k N) atTop (𝓝 v₀) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun N => focus_demod_dist_le hM (E N) (k N) v₀)
    (focusDefect_tendsto_zero hR h₁ h₀ h₂)

/-- The unapplied incident term has norm independent of N.  Taking only
the limit in N leaves exactly this distance to the target. -/
theorem focusFree_dist_tendsto_fixed (hM : 0 < M) (p : V)
    (hR : Tendsto (fun N => k N - focusLead M (E N)) atTop (𝓝 0))
    (h₁ : Tendsto (fun N => focusFastOne (E N)) atTop (𝓝 0))
    (h₀ : Tendsto (fun N => focusSlow (E N)) atTop (𝓝 ((-Complex.I) • v₀)))
    (h₂ : Tendsto (fun N => focusFastTwo (E N)) atTop (𝓝 0)) :
    Tendsto (fun N => dist (focusFree M N p (k N)) v₀) atTop (𝓝 (focusIncidentConstant p / M)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) ?_ (focusDefect_tendsto_zero hR h₁ h₀ h₂)
  intro N
  rw [Real.dist_eq]
  exact focusFree_dist_abs_sub_le hM (E N) p (k N) v₀

end Limits

def focusRate (N : ℕ) : ℝ := (N : ℝ) ^ (-(1 / 6 : ℝ))

def focusAngularRate (N : ℕ) : ℝ := (N : ℝ) ^ (-(1 / 2 : ℝ))

theorem focusRate_tendsto_zero : Tendsto focusRate atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp tendsto_natCast_atTop_atTop

theorem focusAngularRate_le {N : ℕ} (hN : 0 < N) : focusAngularRate N ≤ focusRate N := by
  have h : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact Real.rpow_le_rpow_of_exponent_le h (by norm_num : -(1 / 2 : ℝ) ≤ -(1 / 6 : ℝ))

/-- Inputs to (11).  C bounds the pre-normalization remainder in (10).
A bounds the two fast means and the quadrature error of the slow mean. -/
structure FocusBounds (M A C : ℝ) {N : ℕ} (E : Fin N → V) (k v₀ : V) : Prop where
  angular_nonneg : 0 ≤ A
  scattering : ‖k - focusLead M E‖ ≤ C * focusRate N
  fastOne : ‖focusFastOne E‖ ≤ A * focusAngularRate N
  slow : ‖focusSlow E - (-Complex.I) • v₀‖ ≤ A * focusAngularRate N
  fastTwo : ‖focusFastTwo E‖ ≤ A * focusAngularRate N

def focusTail (M A C : ℝ) (N : ℕ) : ℝ :=
  (2 / (M * Real.sqrt (2 / π)) * C + 6 * A) * focusRate N

theorem focusTail_tendsto_zero (M A C : ℝ) : Tendsto (focusTail M A C) atTop (𝓝 0) := by
  unfold focusTail
  simpa only [mul_zero] using
    focusRate_tendsto_zero.const_mul (2 / (M * Real.sqrt (2 / π)) * C + 6 * A)

theorem FocusBounds.defect_le {M A C : ℝ} {N : ℕ} {E : Fin N → V} {k v₀ : V}
    (h : FocusBounds M A C E k v₀) (hM : 0 < M) (hN : 0 < N) :
    focusDefect M E k v₀ ≤ focusTail M A C N := by
  have hrate := mul_le_mul_of_nonneg_left (focusAngularRate_le hN) h.angular_nonneg
  have hr := mul_le_mul_of_nonneg_left h.scattering
    (show 0 ≤ 2 / (M * Real.sqrt (2 / π)) by positivity)
  unfold focusDefect focusTail
  linarith only [hr, h.fastOne.trans hrate, h.slow.trans hrate, h.fastTwo.trans hrate]

/-- PI525 (11) with explicit constants and all four errors before normalization. -/
theorem FocusBounds.free_dist_le {M A C : ℝ} {N : ℕ} {E : Fin N → V} {k v₀ : V}
    (h : FocusBounds M A C E k v₀) (hM : 0 < M) (hN : 0 < N) (p : V) :
    dist (focusFree M N p k) v₀ ≤ focusIncidentConstant p / M + focusTail M A C N :=
  (focusFree_dist_le hM E p k v₀).trans (add_le_add le_rfl (h.defect_le hM hN))

/-- The order of the two choices is essential.  The constants in the tail
are allowed to depend on M, while the incident term is independent of N. -/
theorem eventually_focusFree_dist_lt {E : (N : ℕ) → Fin N → V} {k : ℕ → ℕ → V}
    {A C : ℕ → ℝ} (p v₀ : V)
    (hb : ∀ᶠ M : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      FocusBounds (M : ℝ) (A M) (C M) (E N) (k M N) v₀)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ M : ℕ in atTop, ∀ᶠ N : ℕ in atTop, dist (focusFree M N p (k M N)) v₀ < δ := by
  have hfirst : ∀ᶠ M : ℕ in atTop, focusIncidentConstant p / (M : ℝ) < δ / 2 :=
    (tendsto_natCast_atTop_atTop.const_div_atTop (focusIncidentConstant p)).eventually_lt_const
      (by positivity)
  filter_upwards [eventually_gt_atTop 0, hb, hfirst] with M hM hbM hfirstM
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  have htail := (focusTail_tendsto_zero M (A M) (C M)).eventually_lt_const
    (show 0 < δ / 2 by positivity)
  filter_upwards [eventually_gt_atTop 0, hbM, htail] with N hN hbN htailN
  exact (hbN.free_dist_le hM' hN p).trans_lt (by linarith only [hfirstM, htailN])

end FPW
