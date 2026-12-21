import FPW.WarpCylinder
import FPW.LogCircle
import Mathlib.Topology.ContinuousMap.Bounded.Normed

noncomputable section

namespace FPW.IncidentWallBasis

open ModeBanach WarpCylinder Set Filter
open scoped Topology

/-- The value and its angular derivative use the same multiplier algebra. -/
abbrev B := BoundedContinuousFunction ℝ ℂ

variable {L x : ℝ} {s k : ℕ}

/-- The unperturbed circle at log-radius x. -/
def base (a x : ℝ) : B :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => (a : ℂ) * Complex.exp (coord x t))
    (continuous_const.mul (Complex.continuous_exp.comp (continuous_iff_continuousAt.mpr
      (fun t => (coord_hasDerivAt_t x t).continuousAt))))
    (|a| * Real.exp x) (fun t => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, coord_re])

theorem base_apply (a x t : ℝ) :
    base a x t = (a : ℂ) * Complex.exp (coord x t) := rfl

theorem base_norm (a x : ℝ) : ‖base a x‖ ≤ |a| * Real.exp x := by
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro t
  rw [base_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, coord_re]

private theorem nonneg_length (hx : x ∈ Icc 0 (2*L)) : 0 ≤ L := by
  linarith [hx.1, hx.2]

/-- Uniform bound for a value, first derivative or second derivative of g. -/
def jetConstant : ℝ := 3 * ∑' n, decay n

theorem jetConstant_nonneg : 0 ≤ jetConstant :=
  mul_nonneg (by norm_num) (tsum_nonneg (fun _ => by unfold decay; positivity))

private theorem jet_estimate (hx : x ∈ Icc 0 (2*L)) (hs : 4 ≤ s) (hk : k ≤ 2)
    (u : ModeBanach.Space) (t : ℝ) :
    ‖jet (coeff L s u) k (coord x t)‖ ≤ jetConstant * ‖u‖ := by
  have hL := nonneg_length hx
  refine (jet_bound (coeff_shapeData hL s u) hs hk (coord_mem hx t)).trans ?_
  unfold budget jetConstant
  have hd : 0 ≤ ∑' n, decay n := tsum_nonneg (fun _ => by unfold decay; positivity)
  exact (mul_le_mul_of_nonneg_right (coeff_shapeSize hL s u) hd).trans_eq (by ring)

private def readJet (hx : x ∈ Icc 0 (2*L)) (hs : 4 ≤ s) (hk : k ≤ 2)
    (u : ModeBanach.Space) : B :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => jet (coeff L s u) k (coord x t))
    ((jet_continuousOn (coeff_shapeData (nonneg_length hx) s u) hs hk).comp_continuous
      (continuous_iff_continuousAt.mpr (fun t => (coord_hasDerivAt_t x t).continuousAt))
      (coord_mem hx)) _ (jet_estimate hx hs hk u)

/-- Decode a single trace as a bounded real-linear map, on either end circle
or anywhere between them. -/
def jets (hx : x ∈ Icc 0 (2*L)) (hs : 4 ≤ s) (hk : k ≤ 2) :
    ModeBanach.Space →L[ℝ] B := by
  have hsum (u : ModeBanach.Space) (t : ℝ) :=
    mode_summable (coeff_shapeData (nonneg_length hx) s u) hs hk (coord_mem hx t)
  let A : ModeBanach.Space →ₗ[ℝ] B :=
    { toFun := readJet hx hs hk
      map_add' := by
        intro u v
        apply BoundedContinuousFunction.ext
        intro t
        change jet (coeff L s (u+v)) k (coord x t) =
          jet (coeff L s u) k (coord x t) + jet (coeff L s v) k (coord x t)
        unfold jet
        rw [← (hsum u t).tsum_add (hsum v t)]
        simp only [mode, coeff_add, Pi.add_apply, mul_add, add_mul]
      map_smul' := by
        intro r u
        apply BoundedContinuousFunction.ext
        intro t
        change jet (coeff L s (r • u)) k (coord x t) =
          r • jet (coeff L s u) k (coord x t)
        unfold jet
        rw [← (hsum u t).tsum_const_smul r]
        apply tsum_congr
        intro n
        simp only [mode, coeff_smul, Pi.smul_apply, Complex.real_smul]
        ring }
  exact A.mkContinuous jetConstant (fun u =>
    BoundedContinuousFunction.norm_le_of_nonempty.mpr (jet_estimate hx hs hk u))

theorem jets_apply (hx : x ∈ Icc 0 (2*L)) (hs : 4 ≤ s) (hk : k ≤ 2)
    (u : ModeBanach.Space) (t : ℝ) :
    jets hx hs hk u t = jet (coeff L s u) k (coord x t) := rfl

theorem jets_norm (hx : x ∈ Icc 0 (2*L)) (hs : 4 ≤ s) (hk : k ≤ 2)
    (u : ModeBanach.Space) : ‖jets hx hs hk u‖ ≤ jetConstant * ‖u‖ :=
  BoundedContinuousFunction.norm_le_of_nonempty.mpr (jet_estimate hx hs hk u)

theorem jets_ev (hx : x ∈ Icc 0 (2*L)) (hs : 4 ≤ s) (u : ModeBanach.Space) (t : ℝ) :
    jets hx hs (by decide : 0 ≤ 2) u t = ev L x s t u := by
  rw [jets_apply, jet_coeff u hs (coord_mem hx t), coord_re, coord_im]

/-- The perturbation of the physical position. -/
def correction (a : ℝ) (hx : x ∈ Icc 0 (2*L)) (hs : 4 ≤ s) :
    ModeBanach.Space →L[ℝ] B :=
  (ContinuousLinearMap.mul ℝ B (base a x)).comp (jets hx hs (by decide : 0 ≤ 2))

/-- The perturbation of the angular tangent, retaining its orientation. -/
def correction' (a : ℝ) (hx : x ∈ Icc 0 (2*L)) (hs : 4 ≤ s) :
    ModeBanach.Space →L[ℝ] B :=
  (ContinuousLinearMap.mul ℝ B (Complex.I • base a x)).comp
    (jets hx hs (by decide : 0 ≤ 2) + jets hx hs (by decide : 1 ≤ 2))

def X (a : ℝ) (hx : x ∈ Icc 0 (2*L)) (hs : 4 ≤ s) (u : ModeBanach.Space) : B :=
  base a x + correction a hx hs u

def X' (a : ℝ) (hx : x ∈ Icc 0 (2*L)) (hs : 4 ≤ s) (u : ModeBanach.Space) : B :=
  Complex.I • base a x + correction' a hx hs u

theorem X_apply (a : ℝ) (hx : x ∈ Icc 0 (2*L)) (hs : 4 ≤ s)
    (u : ModeBanach.Space) (t : ℝ) :
    X a hx hs u t = P a (coeff L s u) (coord x t) := by
  change (a : ℂ) * Complex.exp (coord x t) + (a : ℂ) * Complex.exp (coord x t) *
    jet (coeff L s u) 0 (coord x t) = _
  unfold P
  ring

theorem X'_apply (a : ℝ) (hx : x ∈ Icc 0 (2*L)) (hs : 4 ≤ s)
    (u : ModeBanach.Space) (t : ℝ) :
    X' a hx hs u t = Complex.I * P₁ a (coeff L s u) (coord x t) := by
  change Complex.I * base a x t + (Complex.I * base a x t) *
    (jet (coeff L s u) 0 (coord x t) + jet (coeff L s u) 1 (coord x t)) = _
  rw [base_apply, P₁]
  ring

theorem X_hasDerivAt (a : ℝ) (hx : x ∈ Icc 0 (2*L)) (hs : 4 ≤ s)
    (u : ModeBanach.Space) (t : ℝ) : HasDerivAt (X a hx hs u) (X' a hx hs u t) t := by
  rw [X'_apply]
  exact (P_t a (coeff_shapeData (nonneg_length hx) s u) hs hx t).congr_of_eventuallyEq
    (Filter.Eventually.of_forall (X_apply a hx hs u))

theorem X_C1 (a : ℝ) (hx : x ∈ Icc 0 (2*L)) (hs : 4 ≤ s) (u : ModeBanach.Space) :
    ContDiff ℝ 1 (X a hx hs u) := by
  refine contDiff_one_iff_deriv.mpr
    ⟨fun t => (X_hasDerivAt a hx hs u t).differentiableAt, ?_⟩
  exact (X' a hx hs u).continuous.congr (fun t => (X_hasDerivAt a hx hs u t).deriv.symm)

/-- The two entries can be passed together to a map on the product algebra. -/
def correctionPair (a : ℝ) (hx : x ∈ Icc 0 (2*L)) (hs : 4 ≤ s) :
    ModeBanach.Space →L[ℝ] (B × B) :=
  (correction a hx hs).prod (correction' a hx hs)

def baseline (a x : ℝ) : B × B := (base a x, Complex.I • base a x)

def reading (a : ℝ) (hx : x ∈ Icc 0 (2*L)) (hs : 4 ≤ s)
    (u : ModeBanach.Space) : B × B := (X a hx hs u, X' a hx hs u)

theorem reading_affine (a : ℝ) (hx : x ∈ Icc 0 (2*L)) (hs : 4 ≤ s)
    (u : ModeBanach.Space) :
    reading a hx hs u = baseline a x + correctionPair a hx hs u := rfl

theorem reading_zero (a : ℝ) (hx : x ∈ Icc 0 (2*L)) (hs : 4 ≤ s) :
    reading a hx hs 0 = baseline a x := by rw [reading_affine, map_zero, add_zero]

theorem X_analyticAt (a : ℝ) (hx : x ∈ Icc 0 (2*L)) (hs : 4 ≤ s)
    (u : ModeBanach.Space) : AnalyticAt ℝ (X a hx hs) u :=
  (analyticAt_const (v := base a x)).add ((correction a hx hs).analyticAt u)

theorem X'_analyticAt (a : ℝ) (hx : x ∈ Icc 0 (2*L)) (hs : 4 ≤ s)
    (u : ModeBanach.Space) : AnalyticAt ℝ (X' a hx hs) u :=
  (analyticAt_const (v := Complex.I • base a x)).add ((correction' a hx hs).analyticAt u)

theorem reading_analyticAt (a : ℝ) (hx : x ∈ Icc 0 (2*L)) (hs : 4 ≤ s)
    (u : ModeBanach.Space) : AnalyticAt ℝ (reading a hx hs) u :=
  (analyticAt_const (v := baseline a x)).add ((correctionPair a hx hs).analyticAt u)

theorem reading_hasFDerivAt (a : ℝ) (hx : x ∈ Icc 0 (2*L)) (hs : 4 ≤ s)
    (u : ModeBanach.Space) :
    HasFDerivAt (reading a hx hs) (correctionPair a hx hs) u :=
  (correctionPair a hx hs).hasFDerivAt.const_add (baseline a x)

/-- One shape-independent constant for the two readings at every height. -/
def C (a L : ℝ) : ℝ := |a| * Real.exp (2*L) * (2 * jetConstant)

private theorem base_norm_all (a : ℝ) (hx : x ∈ Icc 0 (2*L)) :
    ‖base a x‖ ≤ |a| * Real.exp (2*L) :=
  (base_norm a x).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx.2) (abs_nonneg _))

theorem correction_norm (a : ℝ) (hx : x ∈ Icc 0 (2*L)) (hs : 4 ≤ s)
    (u : ModeBanach.Space) : ‖correction a hx hs u‖ ≤ C a L * ‖u‖ := by
  change ‖base a x * jets hx hs (by decide : 0 ≤ 2) u‖ ≤ _
  refine (norm_mul_le _ _).trans ((mul_le_mul (base_norm_all a hx)
    (jets_norm hx hs (by decide : 0 ≤ 2) u) (norm_nonneg _) (by positivity)).trans ?_)
  unfold C
  rw [mul_assoc (|a| * Real.exp (2*L))]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (by linarith [jetConstant_nonneg] : jetConstant ≤ 2 * jetConstant)
    (norm_nonneg _)) (by positivity)

theorem correction'_norm (a : ℝ) (hx : x ∈ Icc 0 (2*L)) (hs : 4 ≤ s)
    (u : ModeBanach.Space) : ‖correction' a hx hs u‖ ≤ C a L * ‖u‖ := by
  change ‖(Complex.I • base a x) *
    (jets hx hs (by decide : 0 ≤ 2) u + jets hx hs (by decide : 1 ≤ 2) u)‖ ≤ _
  refine (norm_mul_le _ _).trans ?_
  rw [norm_smul, Complex.norm_I, one_mul]
  refine (mul_le_mul (base_norm_all a hx) ((norm_add_le _ _).trans
    (add_le_add (jets_norm hx hs (by decide : 0 ≤ 2) u)
      (jets_norm hx hs (by decide : 1 ≤ 2) u))) (norm_nonneg _) (by positivity)).trans_eq ?_
  unfold C
  ring

theorem reading_bound (a : ℝ) (hx : x ∈ Icc 0 (2*L)) (hs : 4 ≤ s)
    (u : ModeBanach.Space) :
    ‖reading a hx hs u - baseline a x‖ ≤ C a L * ‖u‖ := by
  rw [reading_affine, add_sub_cancel_left, Prod.norm_def]
  exact max_le (correction_norm a hx hs u) (correction'_norm a hx hs u)

theorem eventually_reading_small (a L : ℝ) (hs : 4 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u : ModeBanach.Space in 𝓝 0, ∀ x : ℝ, ∀ hx : x ∈ Icc 0 (2*L),
      ‖reading a hx hs u - baseline a x‖ < ε := by
  have hc : Continuous (fun u : ModeBanach.Space => C a L * ‖u‖) :=
    continuous_const.mul continuous_norm
  have ht := hc.continuousAt (x := 0) |>.eventually
    (gt_mem_nhds (show C a L * ‖(0 : ModeBanach.Space)‖ < ε by simpa using hε))
  filter_upwards [ht] with u hu x hx
  exact (reading_bound a hx hs u).trans_lt hu

theorem X_recoveredWall (a : ℝ) (hx : x ∈ Icc 0 (2*L)) (hs : 4 ≤ s)
    (u : ModeBanach.Space) (t : ℝ) :
    X a hx hs u t = recoveredWall (a * Real.exp x) (ev L x s) u t := by
  rw [X_apply, P_slice a u hs hx]

theorem X'_ne_zero {a : ℝ} (ha : 0 < a) (hx : x ∈ Icc 0 (2*L))
    (hs : 4 ≤ s) {u : ModeBanach.Space}
    (hsmall : WarpCylinder.Small (2*L) s (coeff L s u)) (t : ℝ) :
    X' a hx hs u t ≠ 0 := by
  rw [X'_apply]
  exact mul_ne_zero Complex.I_ne_zero
    (P₁_ne_zero ha (coeff_shapeData (nonneg_length hx) s u) hs hsmall (coord_mem hx t))

/-- The complex vector obtained by rotating the counterclockwise tangent
clockwise by π/2 equals the increasing-log-radius derivative. -/
theorem outward_vector (a : ℝ) (hx : x ∈ Icc 0 (2*L)) (hs : 4 ≤ s)
    (u : ModeBanach.Space) (t : ℝ) :
    -Complex.I * X' a hx hs u t = P₁ a (coeff L s u) (coord x t) := by
  rw [X'_apply, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]

theorem inner_mem (hL : 0 ≤ L) : (0 : ℝ) ∈ Icc 0 (2*L) := ⟨le_rfl, by positivity⟩

theorem end_mem (hL : 0 ≤ L) : 2*L ∈ Icc 0 (2*L) := ⟨by positivity, le_rfl⟩

theorem X_inner (a : ℝ) (hL : 0 ≤ L) (hs : 4 ≤ s)
    (u : ModeBanach.Space) (t : ℝ) :
    X a (inner_mem hL) hs u t = recoveredWall a (ev L 0 s) u t := by
  rw [X_apply, P_inner a hL u hs]

theorem X_end (a : ℝ) (hL : 0 ≤ L) (hs : 4 ≤ s)
    (u : ModeBanach.Space) (t : ℝ) :
    X a (end_mem hL) hs u t =
      recoveredWall (a * Real.exp (2*L)) (ev L (2*L) s) u t :=
  X_recoveredWall a (end_mem hL) hs u t


/-! Uniform estimates on the actual inner curve. -/

def defect (L : ℝ) (s : ℕ) (u : ModeBanach.Space) : ℝ :=
  (1 + Real.exp (2*L)) * budget (2*L) s (coeff L s u)

theorem eventually_defect_lt (hL : 0 ≤ L) (s : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u : ModeBanach.Space in 𝓝 0, defect L s u < ε := by
  have hc : Continuous (fun u : ModeBanach.Space =>
      (1 + Real.exp (2*L)) * (3 * ‖u‖ * ∑' n, decay n)) := by fun_prop
  have ht := hc.continuousAt (x := 0) |>.eventually
    (gt_mem_nhds (show (1 + Real.exp (2*L)) *
      (3 * ‖(0 : ModeBanach.Space)‖ * ∑' n, decay n) < ε by simpa using hε))
  filter_upwards [ht] with u hu
  have hd : 0 ≤ ∑' n, decay n := tsum_nonneg (fun _ => by unfold decay; positivity)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (coeff_shapeSize hL s u) hd)
    (by positivity : 0 ≤ 1 + Real.exp (2*L))) hu

theorem X_inner_lower {a : ℝ} (ha : 0 < a) (hL : 0 ≤ L) (hs : 4 ≤ s)
    (u : ModeBanach.Space) (t v : ℝ) :
    a * (1 - defect L s u) * ‖wallPhase t - wallPhase v‖ ≤
      ‖X a (inner_mem hL) hs u t - X a (inner_mem hL) hs u v‖ := by
  rw [X_apply, X_apply]
  simpa only [coord, Complex.ofReal_zero, zero_add, wallPhase, defect] using!
    P_secant_lower ha (coeff_shapeData hL s u) hs
      (coord_mem (inner_mem hL) t) (coord_mem (inner_mem hL) v)

theorem X_inner_upper {a : ℝ} (ha : 0 < a) (hL : 0 ≤ L) (hs : 4 ≤ s)
    (u : ModeBanach.Space) (t v : ℝ) :
    ‖X a (inner_mem hL) hs u t - X a (inner_mem hL) hs u v‖ ≤
      a * (1 + defect L s u) * ‖wallPhase t - wallPhase v‖ := by
  let j := fun y => jet (coeff L s u) 0 (coord 0 y)
  let p := wallPhase t - wallPhase v
  let q := wallPhase t * j t - wallPhase v * j v
  have hq : ‖q‖ ≤ defect L s u * ‖p‖ := by
    simpa only [coord, Complex.ofReal_zero, zero_add, wallPhase, defect, p, q, j] using!
      perturbation_secant (coeff_shapeData hL s u) hs
        (coord_mem (inner_mem hL) t) (coord_mem (inner_mem hL) v)
  have he : X a (inner_mem hL) hs u t - X a (inner_mem hL) hs u v =
      (a : ℂ) * (p + q) := by
    rw [X_apply, X_apply]
    simp only [p, q, j, P, coord, Complex.ofReal_zero, zero_add, wallPhase]
    ring
  rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) ha.le
  change ‖p‖ + ‖q‖ ≤ (1 + defect L s u) * ‖p‖
  linarith

theorem X_inner_close {a : ℝ} (ha : 0 < a) (hL : 0 ≤ L) (hs : 4 ≤ s)
    (u : ModeBanach.Space) (t : ℝ) :
    ‖X a (inner_mem hL) hs u t - (a : ℂ) * wallPhase t‖ ≤ a * defect L s u := by
  have h : ‖ev L 0 s t u‖ ≤ budget (2*L) s (coeff L s u) := by
    rw [← jets_ev (inner_mem hL) hs, jets_apply]
    exact jet_bound (coeff_shapeData hL s u) hs (by decide) (coord_mem (inner_mem hL) t)
  rw [X_inner a hL hs, recoveredWall, mul_add, mul_one, add_sub_cancel_left, norm_mul,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le, wallPhase,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  exact mul_le_mul_of_nonneg_left (h.trans (le_mul_of_one_le_left (budget_nonneg _ _ _)
    (le_add_of_nonneg_right (Real.exp_pos _).le))) ha.le

theorem X_inner_norm_lower {a : ℝ} (ha : 0 < a) (hL : 0 ≤ L) (hs : 4 ≤ s)
    (u : ModeBanach.Space) (t : ℝ) :
    a * (1 - defect L s u) ≤ ‖X a (inner_mem hL) hs u t‖ := by
  have ht := norm_sub_norm_le ((a : ℂ) * wallPhase t) (X a (inner_mem hL) hs u t)
  rw [norm_sub_rev, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le, wallPhase,
    Complex.norm_exp_ofReal_mul_I, mul_one] at ht
  have h := X_inner_close ha hL hs u t
  rw [wallPhase] at h
  linarith

theorem X_inner_norm_upper {a : ℝ} (ha : 0 < a) (hL : 0 ≤ L) (hs : 4 ≤ s)
    (u : ModeBanach.Space) (t : ℝ) :
    ‖X a (inner_mem hL) hs u t‖ ≤ a * (1 + defect L s u) := by
  have ht := (norm_sub_norm_le (X a (inner_mem hL) hs u t)
    ((a : ℂ) * wallPhase t)).trans (X_inner_close ha hL hs u t)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le, wallPhase,
    Complex.norm_exp_ofReal_mul_I, mul_one] at ht
  linarith

/-- A fixed interior source circle really lies in the physical domain.
No assumption is made on how the ambient homeomorphism extends inside. -/
theorem closedBall_half_subset {a : ℝ} (ha : 0 < a) (hL : 0 ≤ L) (hs : 4 ≤ s)
    {u : ModeBanach.Space} (hu : defect L s u < 1/2)
    {e : ℂ ≃ₜ ℂ} (he : e 0 = 0) (hi : shapeWall e a = recoveredWall a (ev L 0 s) u) :
    Metric.closedBall (0 : ℂ) (a/2) ⊆ shapeDomain e a := by
  intro p hp
  rw [Metric.mem_closedBall, dist_zero_right] at hp
  have hr : ‖e.symm p‖ < a := by
    by_contra! hbad
    let f := fun y : ℝ => ‖e.symm (y • p)‖
    have hc : Continuous f := (e.symm.continuous.comp
      (continuous_id.smul continuous_const)).norm
    have h0 : f 0 = 0 := by
      change ‖e.symm ((0 : ℝ) • p)‖ = 0
      rw [zero_smul, e.symm_apply_eq.mpr he.symm, norm_zero]
    have h1 : f 1 = ‖e.symm p‖ := by unfold f; rw [one_smul]
    obtain ⟨y, hy, hy'⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
      (show a ∈ Icc (f 0) (f 1) from ⟨h0.trans_le ha.le, hbad.trans_eq h1.symm⟩)
    have hwall : X a (inner_mem hL) hs u (e.symm (y • p)).arg = y • p := by
      rw [X_inner a hL hs, ← hi, shapeWall_apply]
      have hy'' : ‖e.symm (y • p)‖ = a := hy'
      rw [← hy'', wallPhase, Complex.norm_mul_exp_arg_mul_I, e.apply_symm_apply]
    have ht := X_inner_norm_lower ha hL hs u (e.symm (y • p)).arg
    rw [hwall, norm_smul, Real.norm_of_nonneg hy.1] at ht
    have hle := (mul_le_of_le_one_left (norm_nonneg p) hy.2).trans hp
    nlinarith [mul_lt_mul_of_pos_left hu ha]
  exact ⟨_, mem_ball_zero_iff.mpr hr, e.apply_symm_apply _⟩


/-! The very same inner trace on the Haar circle used for layer potentials. -/

open AddCircle
local instance : Fact (0 < (2 : ℝ) * Real.pi) := ⟨by positivity⟩

def y (a : ℝ) (hL : 0 ≤ L) (_hs : 4 ≤ s) (u : ModeBanach.Space) (v : LogTheta) : ℂ :=
  chart a (coeff L s u) (T := 2*L) (⟨0, inner_mem hL⟩, AddCircle.toCircle v)

theorem y_continuous (a : ℝ) (hL : 0 ≤ L) (hs : 4 ≤ s) (u : ModeBanach.Space) :
    Continuous (y a hL hs u) :=
  (chart_continuous a (coeff_shapeData hL s u) hs).comp
    (continuous_const.prodMk AddCircle.continuous_toCircle)

theorem y_real (a : ℝ) (hL : 0 ≤ L) (hs : 4 ≤ s) (u : ModeBanach.Space) (t : ℝ) :
    y a hL hs u (t : LogTheta) = X a (inner_mem hL) hs u t := by
  rw [y, AddCircle.toCircle_apply_mk, div_self (by positivity : 2 * Real.pi ≠ 0), one_mul,
    X_apply]
  simpa only [coord_re, coord_im] using!
    chart_eq_P a (coeff L s u) (coord_mem (inner_mem hL) t)

theorem y_range (a : ℝ) (hL : 0 ≤ L) (hs : 4 ≤ s) (u : ModeBanach.Space) :
    range (y a hL hs u) = range (X a (inner_mem hL) hs u) := by
  ext p
  constructor
  · rintro ⟨v, rfl⟩
    induction v using QuotientAddGroup.induction_on with
    | _ t => exact ⟨t, (y_real a hL hs u t).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨(t : LogTheta), y_real a hL hs u t⟩

theorem y_frontier {a : ℝ} (ha : 0 < a) (hL : 0 ≤ L) (hs : 4 ≤ s)
    {u : ModeBanach.Space} {e : ℂ ≃ₜ ℂ}
    (hi : shapeWall e a = recoveredWall a (ev L 0 s) u) :
    range (y a hL hs u) = frontier (shapeDomain e a) := by
  rw [y_range, ← shapeWall_range e ha, hi]
  exact congrArg range (funext (X_inner a hL hs u))

theorem phase_fourier_one (t : ℝ) : fourier 1 (t : LogTheta) = wallPhase t := by
  rw [fourier_one, AddCircle.toCircle_apply_mk,
    div_self (by positivity : 2 * Real.pi ≠ 0), one_mul, Circle.coe_exp]
  rfl

theorem y_lower {a : ℝ} (ha : 0 < a) (hL : 0 ≤ L) (hs : 4 ≤ s)
    (u : ModeBanach.Space) (t v : LogTheta) :
    a * (1 - defect L s u) * ‖fourier 1 t - fourier 1 v‖ ≤
      ‖y a hL hs u t - y a hL hs u v‖ := by
  induction t using QuotientAddGroup.induction_on with
  | _ θ =>
    induction v using QuotientAddGroup.induction_on with
    | _ φ =>
      rw [y_real, y_real, phase_fourier_one, phase_fourier_one]
      exact X_inner_lower ha hL hs u θ φ

theorem exists_y_lower {a : ℝ} (ha : 0 < a) (hL : 0 ≤ L) (hs : 4 ≤ s)
    {u : ModeBanach.Space} (hu : defect L s u < 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ t v : LogTheta, κ * ‖fourier 1 t - fourier 1 v‖ ≤
      ‖y a hL hs u t - y a hL hs u v‖ :=
  ⟨_, mul_pos ha (sub_pos.mpr hu), y_lower ha hL hs u⟩


end FPW.IncidentWallBasis

