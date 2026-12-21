import FPW.Prelude
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section

namespace FPW

open Filter Topology
open scoped Real

/-- PI525 (6), with precisely N slots numbered from 0 through N - 1. -/
def ringRadius (N : ℕ) : ℝ := (N : ℝ) / 5

def ringAngle {N : ℕ} (j : Fin N) : ℝ :=
  2 * π * (j.val : ℝ) / (N : ℝ)

def ringCenter {N : ℕ} (j : Fin N) : ℂ :=
  (ringRadius N : ℂ) * Complex.exp (Complex.I * (ringAngle j : ℂ))

def ringWeight {N : ℕ} (j : Fin N) : ℝ :=
  2 + Real.cos (ringAngle j - ringRadius N * Real.cos (ringAngle j))

def microRadius (M : ℝ) {N : ℕ} (j : Fin N) : ℝ :=
  Real.exp (-(π * (N : ℝ) / (2 * M * Real.sqrt (ringRadius N) * ringWeight j)))

def microClosedDisk (M : ℝ) {N : ℕ} (j : Fin N) : Set ℂ :=
  Metric.closedBall (ringCenter j) (microRadius M j)

/-- The h = 3 upper envelope is exponential in the square root of N. -/
def microEnvelope (M : ℝ) (N : ℕ) : ℝ :=
  Real.exp (-(5 * π / (6 * M) * Real.sqrt (ringRadius N)))

theorem ringRadius_nonneg (N : ℕ) : 0 ≤ ringRadius N := by
  unfold ringRadius
  positivity

theorem ringRadius_pos {N : ℕ} (hN : 0 < N) : 0 < ringRadius N := by
  unfold ringRadius
  positivity

theorem ringWeight_bounds {N : ℕ} (j : Fin N) : 1 ≤ ringWeight j ∧ ringWeight j ≤ 3 := by
  unfold ringWeight
  generalize ringAngle j - ringRadius N * Real.cos (ringAngle j) = t
  constructor
  · linarith [Real.neg_one_le_cos t]
  · linarith [Real.cos_le_one t]

theorem microRadius_pos (M : ℝ) {N : ℕ} (j : Fin N) : 0 < microRadius M j :=
  Real.exp_pos _

theorem microRadius_le_envelope {M : ℝ} (hM : 0 < M) {N : ℕ} (j : Fin N) :
    microRadius M j ≤ microEnvelope M N := by
  have hR := ringRadius_pos (Nat.zero_lt_of_lt j.isLt)
  have hw : 0 < ringWeight j := lt_of_lt_of_le zero_lt_one (ringWeight_bounds j).1
  unfold microRadius microEnvelope
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  apply (le_div_iff₀ (by positivity : 0 < 2 * M * Real.sqrt (ringRadius N) * ringWeight j)).2
  calc
    _ = 5 * π * (Real.sqrt (ringRadius N)) ^ 2 * ringWeight j / 3 := by
      field_simp
      ring
    _ = π * (N : ℝ) * ringWeight j / 3 := by
      rw [Real.sq_sqrt hR.le]
      unfold ringRadius
      ring
    _ ≤ π * (N : ℝ) := by
      have h := mul_le_mul_of_nonneg_left (ringWeight_bounds j).2
        (show 0 ≤ π * (N : ℝ) by positivity)
      linarith

theorem ringRadius_tendsto_atTop : Tendsto ringRadius atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : 0 < (5 : ℝ))

theorem microEnvelope_tendsto_zero {M : ℝ} (hM : 0 < M) :
    Tendsto (microEnvelope M) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((Real.tendsto_sqrt_atTop.comp ringRadius_tendsto_atTop).const_mul_atTop
      (by positivity : 0 < 5 * π / (6 * M)))

theorem eventually_microRadius_lt {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ j : Fin N, microRadius M j < ε := by
  filter_upwards [(microEnvelope_tendsto_zero hM).eventually (gt_mem_nhds hε)] with N hN j
  exact lt_of_le_of_lt (microRadius_le_envelope hM j) hN

theorem norm_ringCenter {N : ℕ} (j : Fin N) : ‖ringCenter j‖ = ringRadius N := by
  rw [ringCenter, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (ringRadius_nonneg N)]

private theorem norm_unitChord (x y : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))‖ =
      |2 * Real.sin ((x - y) / 2)| := by
  have h : Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ)) =
      Complex.exp (Complex.I * (y : ℂ)) *
        (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add, Complex.ofReal_sub,
      show Complex.I * (y : ℂ) + Complex.I * ((x : ℂ) - (y : ℂ)) =
        Complex.I * (x : ℂ) by ring]
  rw [h, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]

theorem ringCenter_dist_eq {N : ℕ} (i j : Fin N) :
    dist (ringCenter i) (ringCenter j) =
      ringRadius N * |2 * Real.sin ((ringAngle i - ringAngle j) / 2)| := by
  rw [dist_eq_norm, ringCenter, ringCenter, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (ringRadius_nonneg N), norm_unitChord]

private theorem sine_lower {x d : ℝ} (hd : 0 ≤ d) (hx : d ≤ x) (hy : d ≤ π - x) :
    2 / π * d ≤ Real.sin x := by
  have half {t : ℝ} (h : d ≤ t) (ht : t ≤ π / 2) : 2 / π * d ≤ Real.sin t :=
    (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 / π)).trans
      (Real.mul_le_sin (hd.trans h) ht)
  rcases le_total x (π / 2) with h | h
  · exact half hx h
  · rw [← Real.sin_pi_sub x]
    exact half hy (by linarith)

private theorem ringCenter_dist_of_lt {N : ℕ} {i j : Fin N} (hij : i < j) :
    4 / 5 ≤ dist (ringCenter i) (ringCenter j) := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have hij' : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
    exact_mod_cast (show i.val + 1 ≤ j.val from hij)
  have hj : (j.val : ℝ) + 1 ≤ (N : ℝ) := by
    exact_mod_cast (show j.val + 1 ≤ N from j.isLt)
  have hi : 0 ≤ (i.val : ℝ) := by positivity
  have hp : 0 ≤ π / (N : ℝ) := by positivity
  have heq : (ringAngle j - ringAngle i) / 2 =
      π / (N : ℝ) * ((j.val : ℝ) - (i.val : ℝ)) := by
    unfold ringAngle
    ring
  have hleft : π / N ≤ (ringAngle j - ringAngle i) / 2 := by
    rw [heq]
    exact le_mul_of_one_le_right hp (by linarith)
  have hright : π / N ≤ π - (ringAngle j - ringAngle i) / 2 := by
    rw [heq]
    have h := mul_le_mul_of_nonneg_left
      (show (j.val : ℝ) - (i.val : ℝ) + 1 ≤ (N : ℝ) by linarith) hp
    rw [div_mul_cancel₀ _ hN.ne'] at h
    linarith
  have hs := sine_lower hp hleft hright
  rw [dist_comm, ringCenter_dist_eq]
  calc
    (4 : ℝ) / 5 = ringRadius N * (2 * (2 / π * (π / N))) := by
      unfold ringRadius
      field_simp
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (ringRadius_nonneg N)
      exact (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 2)).trans (le_abs_self _)

theorem ringCenter_dist_lower {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    4 / 5 ≤ dist (ringCenter i) (ringCenter j) := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact ringCenter_dist_of_lt h
  · rw [dist_comm]
    exact ringCenter_dist_of_lt h

theorem microEnvelope_eq (M : ℝ) (N : ℕ) :
    microEnvelope M N = Real.exp (-(π * Real.sqrt 5 / (6 * M) * Real.sqrt (N : ℝ))) := by
  have hs : 5 * Real.sqrt (ringRadius N) = Real.sqrt 5 * Real.sqrt (N : ℝ) := by
    unfold ringRadius
    rw [Real.sqrt_div (by positivity : 0 ≤ (N : ℝ)), ← mul_div_assoc,
      div_eq_iff (by positivity : Real.sqrt 5 ≠ 0)]
    calc
      _ = (Real.sqrt 5 * Real.sqrt 5) * Real.sqrt (N : ℝ) := by
        rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
      _ = _ := by ring
  unfold microEnvelope
  rw [show 5 * π / (6 * M) * Real.sqrt (ringRadius N) =
    π / (6 * M) * (5 * Real.sqrt (ringRadius N)) by ring, hs]
  ring_nf

/-- No angular mode or separation assumption is imposed on the weights. -/
theorem microClosedDisk_gap {M : ℝ} {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    (hi : microRadius M i < 1 / 4) (hj : microRadius M j < 1 / 4)
    {x y : ℂ} (hx : x ∈ microClosedDisk M i) (hy : y ∈ microClosedDisk M j) :
    3 / 10 ≤ dist x y := by
  have hx' : dist (ringCenter i) x ≤ microRadius M i := Metric.mem_closedBall'.mp hx
  have hy' : dist y (ringCenter j) ≤ microRadius M j := Metric.mem_closedBall.mp hy
  linarith [dist_triangle4 (ringCenter i) x y (ringCenter j), ringCenter_dist_lower hij]

theorem microClosedDisk_outside {M B : ℝ} {N : ℕ} {j : Fin N}
    (hB : B + 2 ≤ ringRadius N) (hj : microRadius M j < 1 / 4)
    {x : ℂ} (hx : x ∈ microClosedDisk M j) : B + 1 ≤ ‖x‖ := by
  have hx' : dist (ringCenter j) x ≤ microRadius M j := Metric.mem_closedBall'.mp hx
  have ht := dist_triangle (ringCenter j) x 0
  rw [dist_zero_right, norm_ringCenter, dist_zero_right] at ht
  linarith

/-- All estimates hold simultaneously for a single finite ring. -/
structure RingGeometry (M B : ℝ) (N : ℕ) : Prop where
  n_pos : 0 < N
  ring_large : B + 2 ≤ ringRadius N
  radius_pos : ∀ j : Fin N, 0 < microRadius M j
  radius_le : ∀ j : Fin N, microRadius M j ≤ microEnvelope M N
  radius_lt : ∀ j : Fin N, microRadius M j < 1 / 4
  outside : ∀ (j : Fin N) (x : ℂ), x ∈ microClosedDisk M j → B + 1 ≤ ‖x‖
  center_gap : ∀ (j : Fin N) (x : ℂ), x ∈ microClosedDisk M j →
    ∀ y ∈ Metric.closedBall (0 : ℂ) B, 1 ≤ dist x y
  pair_gap : ∀ (i j : Fin N), i ≠ j → ∀ x ∈ microClosedDisk M i,
    ∀ y ∈ microClosedDisk M j, 3 / 10 ≤ dist x y

theorem RingGeometry.pairwise_disjoint {M B : ℝ} {N : ℕ} (h : RingGeometry M B N) :
    Pairwise (fun i j : Fin N => Disjoint (microClosedDisk M i) (microClosedDisk M j)) := by
  intro i j hij
  unfold microClosedDisk
  apply Metric.closedBall_disjoint_closedBall
  linarith [h.radius_lt i, h.radius_lt j, ringCenter_dist_lower hij]

theorem RingGeometry.center_disjoint {M B : ℝ} {N : ℕ} (h : RingGeometry M B N) (j : Fin N) :
    Disjoint (microClosedDisk M j) (Metric.closedBall (0 : ℂ) B) := by
  unfold microClosedDisk
  apply Metric.closedBall_disjoint_closedBall
  rw [dist_zero_right, norm_ringCenter]
  linarith [h.radius_lt j, h.ring_large]

/-- PI525 §2, for each fixed M > 0 and each fixed central ball. -/
theorem eventually_ringGeometry {M : ℝ} (hM : 0 < M) (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, RingGeometry M B N := by
  filter_upwards [eventually_ge_atTop 1,
    ringRadius_tendsto_atTop.eventually (eventually_ge_atTop (B + 2)),
    eventually_microRadius_lt hM (by norm_num : (0 : ℝ) < 1 / 4)] with N hN hB hρ
  refine ⟨hN, hB, microRadius_pos M, microRadius_le_envelope hM, hρ, ?_, ?_, ?_⟩
  · intro j x hx
    exact microClosedDisk_outside hB (hρ j) hx
  · intro j x hx y hy
    have hy' : ‖y‖ ≤ B := by simpa only [Metric.mem_closedBall, dist_zero_right] using hy
    have ht := dist_triangle x y 0
    rw [dist_zero_right, dist_zero_right] at ht
    linarith [microClosedDisk_outside hB (hρ j) hx]
  · intro i j hij x hx y hy
    exact microClosedDisk_gap hij (hρ i) (hρ j) hx hy

/-- The avoided ball may also have a prescribed nonzero center. -/
theorem eventually_microClosedDisk_gap_ball {M : ℝ} (hM : 0 < M) (z : ℂ) (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ j : Fin N, ∀ x ∈ microClosedDisk M j,
      ∀ y ∈ Metric.closedBall z B, 1 ≤ dist x y := by
  filter_upwards [eventually_ringGeometry hM (B + ‖z‖)] with N hG j x hx y hy
  apply hG.center_gap j x hx y
  rw [Metric.mem_closedBall, dist_zero_right]
  have ht := dist_triangle y z 0
  rw [dist_zero_right, dist_zero_right] at ht
  linarith [Metric.mem_closedBall.mp hy]

end FPW
