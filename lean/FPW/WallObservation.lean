import FPW.WallVariation
import FPW.WallSolve
import FPW.IncidentWallBasis
import FPW.CenterReturn
import FPW.WarpPullback
import FPW.RegularEvaluation

/-!
# Observation of the moving physical layer on the middle circle

A positive separation at the two circular base radii permits a globally
continuous extension of the kernel away from the small shape neighbourhood.
On that neighbourhood the operator evaluates the physical Hankel kernel.
-/

noncomputable section
namespace FPW.WallObservation

open Set Filter Topology MeasureTheory AddCircle ModeBanach WallVariation
open scoped Real ENNReal

local instance : Fact (0 < (2 : ℝ) * π) := ⟨by positivity⟩


abbrev Kernel := C(LogTheta × LogTheta, ℂ)
abbrev Observation := LogCircleL2 →L[ℂ] C(LogTheta, ℂ)

def integrate (k : Kernel) (f : LogCircleL2) (u : LogTheta) : ℂ :=
  ∫ v, f v * k (u,v) ∂logCircleMeasure

theorem integrate_integrable (k : Kernel) (f : LogCircleL2) (u : LogTheta) :
    Integrable (fun v => f v * k (u,v)) logCircleMeasure := by
  have hi := (Lp.memLp f).integrable (by norm_num)
  have hc : Continuous (fun v => k (u, v)) :=
    k.continuous.comp (continuous_const.prodMk continuous_id)
  refine Integrable.mono' (hi.norm.mul_const ‖k‖)
    (hi.aestronglyMeasurable.mul hc.aestronglyMeasurable) ?_
  filter_upwards with v
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (k.norm_coe_le_norm _) (norm_nonneg _)

theorem integrate_continuous (k : Kernel) (f : LogCircleL2) :
    Continuous (integrate k f) := by
  refine continuous_of_dominated (F := fun u v => f v * k (u,v))
    (fun u => (integrate_integrable k f u).aestronglyMeasurable) ?_
    (((Lp.memLp f).integrable (by norm_num)).norm.mul_const ‖k‖) ?_
  · intro u
    filter_upwards with v
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (k.norm_coe_le_norm _) (norm_nonneg _)
  · filter_upwards with v
    exact continuous_const.mul (k.continuous.comp (continuous_id.prodMk continuous_const))

theorem integrate_bound (k : Kernel) (f : LogCircleL2) (u : LogTheta) :
    ‖integrate k f u‖ ≤ ‖k‖ * ‖f‖ := by
  have hi := (Lp.memLp f).integrable (by norm_num)
  refine (norm_integral_le_of_norm_le (hi.norm.mul_const ‖k‖) ?_).trans ?_
  · filter_upwards with v
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (k.norm_coe_le_norm _) (norm_nonneg _)
  · rw [integral_mul_const, mul_comm]
    exact mul_le_mul_of_nonneg_left (WallSolve.density_l1 f) (norm_nonneg _)

private def applyLinear (k : Kernel) : LogCircleL2 →ₗ[ℂ] C(LogTheta, ℂ) where
  toFun f := ⟨integrate k f, integrate_continuous k f⟩
  map_add' f g := by
    apply ContinuousMap.ext
    intro u
    change integrate k (f+g) u = integrate k f u + integrate k g u
    unfold integrate
    rw [← integral_add (integrate_integrable k f u) (integrate_integrable k g u)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add f g] with v hv
    rw [hv, Pi.add_apply, add_mul]
  map_smul' c f := by
    apply ContinuousMap.ext
    intro u
    change integrate k (c • f) u = c * integrate k f u
    unfold integrate
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c f] with v hv
    rw [hv, Pi.smul_apply, smul_eq_mul, mul_assoc]

private def applyOp (k : Kernel) : Observation :=
  (applyLinear k).mkContinuous ‖k‖ (fun f =>
    (ContinuousMap.norm_le _ (by positivity)).mpr (integrate_bound k f))

private def assembleLinear : Kernel →ₗ[ℂ] Observation where
  toFun := applyOp
  map_add' k l := by
    apply ContinuousLinearMap.ext
    intro f
    apply ContinuousMap.ext
    intro u
    change integrate (k+l) f u = integrate k f u + integrate l f u
    unfold integrate
    rw [← integral_add (integrate_integrable k f u) (integrate_integrable l f u)]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [ContinuousMap.add_apply, mul_add]
  map_smul' c k := by
    apply ContinuousLinearMap.ext
    intro f
    apply ContinuousMap.ext
    intro u
    change integrate (c • k) f u = c * integrate k f u
    unfold integrate
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_left_comm (f v) c]

/-- A continuous kernel defines the observation operator in the sup norm. -/
def assemble : Kernel →L[ℂ] Observation := by
  apply assembleLinear.mkContinuous 1
  intro k
  rw [one_mul]
  exact (applyOp k).opNorm_le_bound (norm_nonneg _) fun f =>
    (ContinuousMap.norm_le _ (by positivity)).mpr (integrate_bound k f)

theorem assemble_apply (k : Kernel) (f : LogCircleL2) (u : LogTheta) :
    assemble k f u = ∫ v, f v * k (u,v) ∂logCircleMeasure := rfl


variable {s : ℕ} {x r : ℝ}

theorem inner_mem : (0 : ℝ) ∈ Icc 0 (2*gap) :=
  IncidentWallBasis.inner_mem gap_pos.le
theorem middle_mem : gap ∈ Icc 0 (2*gap) :=
  ⟨gap_pos.le, by linarith [gap_pos]⟩

theorem moving_zero (r : ℝ) (hx : x ∈ Icc 0 (2*gap)) (hs : 4 ≤ s) :
    moving r x s 0 = diskSource 0 r := by
  funext u
  induction u using QuotientAddGroup.induction_on with
  | _ t =>
    rw [moving, value_real hx hs, map_zero, add_zero, mul_one, diskSource, zero_add]

theorem y_eq (hs : 4 ≤ s) (g : Space) :
    IncidentWallBasis.y a gap_pos.le hs g = moving a 0 s g := by
  funext u
  induction u using QuotientAddGroup.induction_on with
  | _ t =>
    rw [IncidentWallBasis.y_real, IncidentWallBasis.X_inner a gap_pos.le hs, moving_real a inner_mem hs]

theorem moving_continuous (r x : ℝ) (s : ℕ) (g : Space) : Continuous (moving r x s g) := by
  unfold moving
  fun_prop

def curve (r x : ℝ) (s : ℕ) (g : Space) : C(LogTheta, ℂ) :=
  ⟨moving r x s g, moving_continuous r x s g⟩

theorem curve_bound (r : ℝ) (hx : x ∈ Icc 0 (2*gap)) (hs : 4 ≤ s) (g h : Space) :
    ‖curve r x s g - curve r x s h‖ ≤ |r| * traceBound s * ‖g - h‖ := by
  apply (ContinuousMap.norm_le_of_nonempty _).mpr
  intro u
  induction u using QuotientAddGroup.induction_on with
  | _ t =>
    change ‖moving r x s g _ - moving r x s h _‖ ≤ _
    rw [moving_real _ hx hs, moving_real _ hx hs, recoveredWall, recoveredWall,
      ← mul_sub, add_sub_add_left_eq_sub, ← map_sub, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, show ‖wallPhase t‖ = 1 from Complex.norm_exp_ofReal_mul_I t,
      mul_one, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ev_bound hx (by omega) t _) (abs_nonneg _)

theorem curve_continuous (r : ℝ) (hx : x ∈ Icc 0 (2*gap)) (hs : 4 ≤ s) :
    Continuous (curve r x s) := by
  have h : LipschitzWith ⟨|r| * traceBound s,
      mul_nonneg (abs_nonneg _) (traceBound_pos s).le⟩ (curve r x s) :=
    lipschitzWith_iff_norm_sub_le.mpr (curve_bound r hx hs)
  exact h.continuous

/-- The first source is the true moving wall and the second is fixed. -/
def source (s : ℕ) (g : Space) (fixed : Bool) : C(LogTheta, ℂ) :=
  if fixed then ⟨diskSource 0 (a/2), diskSource_continuous _ _⟩ else curve a 0 s g

theorem source_continuous (hs : 4 ≤ s) (fixed : Bool) :
    Continuous (fun g => source s g fixed) := by
  cases fixed
  · exact curve_continuous a inner_mem hs
  · exact continuous_const


def clearance : ℝ := (b-a)/2

theorem clearance_pos : 0 < clearance :=
  half_pos (sub_pos.mpr besselJ1_first_two.2.1)

def away (z : ℂ) : ℂ := physicalH0 (max clearance ‖z‖)

theorem away_continuous : Continuous away := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  have h : 0 < max clearance ‖z‖ := clearance_pos.trans_le (le_max_left _ _)
  exact (hasDerivAt_physicalH0 h).continuousAt.comp (f := fun z : ℂ => max clearance ‖z‖)
    (show ContinuousAt (fun z : ℂ => max clearance ‖z‖) z by fun_prop)

def kernel (s : ℕ) (g : Space) (fixed : Bool) : Kernel :=
  ⟨fun uv => away (curve b gap s g uv.1 - source s g fixed uv.2),
    away_continuous.comp
      (((curve b gap s g).continuous.comp continuous_fst).sub
        ((source s g fixed).continuous.comp continuous_snd))⟩

theorem kernel_continuous (hs : 4 ≤ s) (fixed : Bool) :
    Continuous (fun g => kernel s g fixed) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact away_continuous.comp
    (((curve_continuous b middle_mem hs).comp continuous_fst |>.eval
      (continuous_fst.comp continuous_snd)).sub
      (((source_continuous hs fixed).comp continuous_fst).eval
        (continuous_snd.comp continuous_snd)))

def B (s : ℕ) (g : Space) : Observation :=
  (assemble (kernel s g false)).comp WallDiagonal.outer +
  (assemble (kernel s g true)).comp WallDiagonal.inner

theorem B_continuous (hs : 4 ≤ s) : Continuous (B s) :=
  ((assemble.continuous.comp (kernel_continuous hs false)).clm_comp continuous_const).add
    ((assemble.continuous.comp (kernel_continuous hs true)).clm_comp continuous_const)


theorem disk_norm {r : ℝ} (hr : 0 < r) (u : LogTheta) :
    ‖diskSource 0 r u‖ = r := by
  rw [diskSource, zero_add, norm_mul, Complex.norm_of_nonneg hr.le,
    fourier_one, Circle.norm_coe, mul_one]

theorem a_pos : 0 < a := besselJ1_first_two.1
theorem a_lt_b : a < b := besselJ1_first_two.2.1
theorem b_pos : 0 < b := a_pos.trans a_lt_b

theorem norm_moving_eventually (hr : 0 < r) (hx : x ∈ Icc 0 (2*gap)) (hs : 4 ≤ s)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ g in 𝓝 (0 : Space), ∀ u, |‖moving r x s g u‖ - r| < ε := by
  have hc := curve_continuous r hx hs
  have hl := (hc.sub (continuous_const (y := curve r x s 0))).norm.tendsto 0
  filter_upwards [hl.eventually (gt_mem_nhds (show ‖curve r x s 0 - curve r x s 0‖ < ε by
    simpa only [sub_self, norm_zero] using hε))] with g hg
  intro u
  have h := (curve r x s g - curve r x s 0).norm_coe_le_norm u
  change ‖moving r x s g u - moving r x s 0 u‖ ≤ _ at h
  have hp := lt_of_le_of_lt (abs_norm_sub_norm_le _ _) (h.trans_lt hg)
  rwa [moving_zero r hx hs, disk_norm hr] at hp

theorem separated (hs : 4 ≤ s) :
    ∀ᶠ g in 𝓝 (0 : Space), ∀ (fixed : Bool) (u v : LogTheta),
      clearance < ‖moving b gap s g u - source s g fixed v‖ := by
  have h := half_pos clearance_pos
  filter_upwards [norm_moving_eventually a_pos inner_mem hs h,
    norm_moving_eventually b_pos middle_mem hs h] with g ha hb
  intro fixed u v
  have h₁ := (abs_lt.mp (hb u)).1
  have h₂ : ‖source s g fixed v‖ < a + clearance/2 := by
    cases fixed
    · change ‖moving a 0 s g v‖ < _
      linarith [(abs_lt.mp (ha v)).2]
    · change ‖diskSource 0 (a/2) v‖ < _
      rw [disk_norm (half_pos a_pos)]
      linarith [a_pos]
  refine lt_of_lt_of_le ?_ (norm_sub_norm_le _ _)
  unfold clearance at *
  linarith

def field (hs : 4 ≤ s) (g : Space) (f : LogCircleL2) : Field :=
  centerTwoLayers (IncidentWallBasis.y a gap_pos.le hs g) (diskSource 0 (a/2))
    (WallDiagonal.outer f) (WallDiagonal.inner f)

theorem B_field (hs : 4 ≤ s) :
    ∀ᶠ g in 𝓝 (0 : Space), ∀ f u, B s g f u = field hs g f (moving b gap s g u) := by
  filter_upwards [separated hs] with g hg
  have hd (fixed : Bool) (f : LogCircleL2) (u : LogTheta) :
      assemble (kernel s g fixed) f u =
        layerField logCircleMeasure (source s g fixed) f physicalH0 (moving b gap s g u) := by
    rw [assemble_apply, layerField]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    change f v * physicalH0 (max clearance ‖moving b gap s g u - source s g fixed v‖) = _
    rw [max_eq_right (hg fixed u v).le]
  intro f u
  rw [B, add_apply, ContinuousMap.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hd, hd, field,
    centerTwoLayers, Pi.add_apply, y_eq hs]
  rfl

theorem B_zero (hs : 4 ≤ s) (f : LogCircleL2) (u : LogTheta) :
    B s 0 f u = WallDiagonal.layer f (diskSource 0 b u) := by
  rw [(B_field hs).self_of_nhds, field, centerTwoLayers, Pi.add_apply,
    y_eq hs, moving_zero b middle_mem hs, moving_zero a inner_mem hs]
  rfl


theorem eventually_inside {D : ℝ} (hr : 0 < r) (hD : r < D)
    (hx : x ∈ Icc 0 (2*gap)) (hs : 4 ≤ s) :
    ∀ᶠ g in 𝓝 (0 : Space), ∀ t, ‖moving r x s g t‖ < D := by
  filter_upwards [norm_moving_eventually hr hx hs (sub_pos.mpr hD)] with g hg
  exact fun t => by linarith [(abs_lt.mp (hg t)).2]

variable {V : Type*}

/-- The same unweighted physical modes as for the real cylinder pullback. -/
def modes (s : ℕ) (J : V → Field) (σ : Space → V → Field) (p : Space × V) :=
  WallModes.mode (WarpPullback.U a (WarpCylinder.coeff gap s p.1)
    (fun X => J p.2 X + σ p.1 p.2 X))

theorem modes_middle (hs : 4 ≤ s) (J : V → Field) (σ : Space → V → Field)
    (p : Space × V) (j : ℤ) :
    modes s J σ p j gap =
      fourierCoeff (fun u => J p.2 (moving b gap s p.1 u) +
        σ p.1 p.2 (moving b gap s p.1 u)) j := by
  apply WallModes.mean_eq_fourierCoeff
  intro t
  rw [moving_outer hs]
  rfl

theorem modes_outer {D : ℝ} (hD : b < D) (hs : 4 ≤ s)
    {J : V → Field} {v₀ : V} (hJ : ∀ X, ‖X‖ < D → J v₀ X = besselV0 X)
    {σ : Space → V → Field} {ρ : Space → LogCircleL2}
    (hσ : ∀ᶠ g in 𝓝 (0 : Space), σ g v₀ = field hs g (ρ g)) :
    ∀ᶠ g in 𝓝 (0 : Space), ∀ j, modes s J σ (g, v₀) j gap =
      fourierCoeff (incoming b gap s g + ⇑(B s g (ρ g))) j := by
  filter_upwards [hσ, B_field hs, eventually_inside b_pos hD middle_mem hs] with g he hB hg
  intro j
  rw [modes_middle hs]
  refine congrFun (fourierCoeff_congr_ae (Eventually.of_forall fun t => ?_)) j
  dsimp only [Pi.add_apply, incoming]
  rw [hJ _ (hg t), he, hB]


/-- Solver adapter. Only the operator equation and the local incident
trace identify the base density and the inner boundary equation. -/
theorem variations {D : ℝ} (hD : b < D) (hs : 4 ≤ s)
    {J : V → Field} {v₀ : V} (hJ : ∀ X, ‖X‖ < D → J v₀ X = besselV0 X)
    {σ : Space → V → Field} {ρ : Space → LogCircleL2}
    (hσ : ∀ᶠ g in 𝓝 (0 : Space), σ g v₀ = field hs g (ρ g))
    {A : Space → WallSolve.LayerOp} (hA : ContinuousAt A 0)
    (hA0 : A 0 = WallDiagonal.equiv.toContinuousLinearMap)
    (hd : DifferentiableAt ℝ ρ 0)
    {q : Space → CircleSelf.Trace}
    (hq : ∀ᶠ g in 𝓝 (0 : Space), CircleSelf.trace (q g) =ᵐ[logCircleMeasure]
      fun t => J v₀ (moving a 0 s g t))
    (he : ∀ᶠ g in 𝓝 (0 : Space), A g (ρ g) = -q g) :
    Variations s (modes s J σ) v₀ := by
  have hi : ∀ᶠ g in 𝓝 (0 : Space),
      incoming a 0 s g + CircleSelf.trace (A g (ρ g)) =ᵐ[logCircleMeasure] 0 := by
    filter_upwards [hq, he, eventually_inside a_pos (a_lt_b.trans hD) inner_mem hs] with g hq' he' hg
    have hn := CrossDisk.trace_add_ae (q g) (-q g)
    rw [add_neg_cancel] at hn
    filter_upwards [hn, hq', Lp.coeFn_zero ℂ 2 logCircleMeasure] with t ht ht' hz
    rw [ht', hJ _ (hg t)] at ht
    rw [Pi.add_apply, he', incoming, ← ht]
    change (0 : ℂ) + (0 : LogCircleL2) t = 0
    rw [zero_add, hz]
    rfl
  exact variations_of_operators hs hA hA0 (B_continuous hs).continuousAt (B_zero hs)
    (density_zero hs hA0 hi) hd hi (modes_outer hD hs hJ hσ)


abbrev Input := RegularInput.V
abbrev Reader := Input →L[ℂ] CircleSelf.Trace
abbrev Response := CircleSelf.Trace →L[ℂ] LogCircleL2

private theorem diff_post {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Space → E}
    (T : E →L[ℝ] F) (hf : AnalyticAt ℝ f 0) :
    DifferentiableAt ℝ (fun g => T (f g)) 0 :=
  T.differentiableAt.comp 0 hf.differentiableAt

/-- Differentiation here is over ℝ, although both operators on the trace
spaces are complex linear. -/
theorem density_diff {S : Space → Response} {Q : Space → Reader}
    (hS : AnalyticAt ℝ S 0) (hQ : AnalyticAt ℝ Q 0) (v : Input) :
    DifferentiableAt ℝ (fun g => S g (Q g v)) 0 := by
  let T : Response →L[ℝ] (CircleSelf.Trace →L[ℝ] LogCircleL2) :=
    ContinuousLinearMap.restrictScalarsL ℂ CircleSelf.Trace LogCircleL2 ℝ ℝ
  let U : Reader →L[ℝ] CircleSelf.Trace :=
    (ContinuousLinearMap.apply ℂ CircleSelf.Trace v).restrictScalars ℝ
  have hS' : DifferentiableAt ℝ (fun g => T (S g)) 0 :=
    diff_post (E := Response) (F := CircleSelf.Trace →L[ℝ] LogCircleL2) T hS
  have hQ' : DifferentiableAt ℝ (fun g => U (Q g)) 0 :=
    diff_post (E := Reader) (F := CircleSelf.Trace) U hQ
  exact hS'.clm_apply hQ'

def scattered (hs : 4 ≤ s) (S : Space → Response) (Q : Space → Reader) (g : Space)
    (v : Input) : Field := field hs g (S g (Q g v))

theorem variations_regular {D : ℝ} (hD : b < D) (hs : 4 ≤ s)
    {A : Space → WallSolve.LayerOp} {S : Space → Response} {Q : Space → Reader}
    (hA : AnalyticAt ℝ A 0) (hA0 : A 0 = WallDiagonal.equiv.toContinuousLinearMap)
    (hS : AnalyticAt ℝ S 0) (hQ : AnalyticAt ℝ Q 0)
    (he : ∀ᶠ g in 𝓝 (0 : Space), ∀ q, A g (S g q) = -q)
    (hq : ∀ᶠ g in 𝓝 (0 : Space), ∀ v, CircleSelf.trace (Q g v) =ᵐ[logCircleMeasure]
      fun t => RegularInput.evaluate D v (IncidentWallBasis.y a gap_pos.le hs g t)) :
    Variations s (modes s (RegularInput.evaluate D) (scattered hs S Q)) (RegularInput.base D) := by
  refine variations hD hs (v₀ := RegularInput.base D) (J := RegularInput.evaluate D)
    (fun _ h => RegularInput.evaluate_base h) (ρ := fun g => S g (Q g (RegularInput.base D)))
    (Eventually.of_forall fun _ => rfl) hA.continuousAt hA0 (density_diff hS hQ _)
    (q := fun g => Q g (RegularInput.base D)) ?_ ?_
  · filter_upwards [hq] with g hg
    rw [← y_eq hs]
    exact hg _
  · exact he.mono fun _ hg => hg _


theorem field_zero (hs : 4 ≤ s) (g : Space) : field hs g 0 = 0 := by
  have hz (y : LogTheta → ℂ) :
      layerField logCircleMeasure y (0 : LogCircleL2) physicalH0 = 0 := by
    funext X
    unfold layerField
    refine (integral_eq_zero_of_ae ?_)
    filter_upwards [Lp.coeFn_zero ℂ 2 logCircleMeasure] with u hu
    rw [hu, Pi.zero_apply, zero_mul]
  rw [field, centerTwoLayers, map_zero, map_zero, hz, hz, add_zero]

theorem reader_zero {D : ℝ} (hD : a < D) (hs : 4 ≤ s) {Q : Space → Reader}
    (hq : ∀ᶠ g in 𝓝 (0 : Space), ∀ v, CircleSelf.trace (Q g v) =ᵐ[logCircleMeasure]
      fun t => RegularInput.evaluate D v (IncidentWallBasis.y a gap_pos.le hs g t)) :
    Q 0 (RegularInput.base D) = 0 := by
  have h := hq.self_of_nhds (RegularInput.base D)
  rw [y_eq hs, moving_zero a inner_mem hs] at h
  apply CircleSelf.trace_ext
  filter_upwards [h, Lp.coeFn_zero ℂ 2 logCircleMeasure] with u hu hz
  rw [hu, RegularInput.evaluate_base (by rw [disk_norm a_pos]; exact hD),
    besselV0, disk_norm a_pos, besselJ1_first_two.2.2.1, Complex.ofReal_zero, zero_mul, zero_div]
  change (0 : ℂ) = 0 + (0 : LogCircleL2) u
  rw [zero_add, hz]
  rfl

theorem scattered_zero {D : ℝ} (hD : a < D) (hs : 4 ≤ s) (S : Space → Response)
    {Q : Space → Reader}
    (hq : ∀ᶠ g in 𝓝 (0 : Space), ∀ v, CircleSelf.trace (Q g v) =ᵐ[logCircleMeasure]
      fun t => RegularInput.evaluate D v (IncidentWallBasis.y a gap_pos.le hs g t)) :
    scattered hs S Q 0 (RegularInput.base D) = 0 := by
  rw [scattered, reader_zero hD hs hq, map_zero, field_zero]


/-- The full complex-linear density operator for each real shape. -/
def composeDensity (S : Space → Response) (Q : Space → Reader) (g : Space) :
    Input →L[ℂ] LogCircleL2 := (S g).comp (Q g)

set_option synthInstance.maxSize 512 in
theorem composeDensity_analytic {S : Space → Response} {Q : Space → Reader}
    (hS : AnalyticAt ℝ S 0) (hQ : AnalyticAt ℝ Q 0) :
    AnalyticAt ℝ (composeDensity S Q) 0 := by
  have h := ContinuousLinearMap.analyticAt_bilinear (𝕜 := ℂ)
    (E := Response) (F := Reader) (G := Input →L[ℂ] LogCircleL2)
    (ContinuousLinearMap.compL ℂ Input CircleSelf.Trace LogCircleL2) (S 0, Q 0)
  exact (h.restrictScalars (𝕜 := ℝ)).comp
    (f := fun g => (S g, Q g)) (x := (0 : Space)) (hS.prod hQ)

theorem composeDensity_zero {D : ℝ} (hD : a < D) (hs : 4 ≤ s) (S : Space → Response)
    {Q : Space → Reader}
    (hq : ∀ᶠ g in 𝓝 (0 : Space), ∀ v, CircleSelf.trace (Q g v) =ᵐ[logCircleMeasure]
      fun t => RegularInput.evaluate D v (IncidentWallBasis.y a gap_pos.le hs g t)) :
    composeDensity S Q 0 (RegularInput.base D) = 0 := by
  rw [composeDensity, ContinuousLinearMap.comp_apply, reader_zero hD hs hq, map_zero]


/-! ## Instantiation with the actual WallSolve inverse -/

/-- Use the same underlying real map as the finite-array return theorem. -/
def input (Q : Space → Reader) (g : Space) : Input →L[ℝ] CircleSelf.Trace :=
  (Q g).restrictScalars ℝ

theorem input_analytic {Q : Space → Reader} (hQ : AnalyticAt ℝ Q 0) :
    AnalyticAt ℝ (input Q) 0 := by
  let T : Reader →L[ℝ] Input →L[ℝ] CircleSelf.Trace :=
    ContinuousLinearMap.restrictScalarsL ℂ Input CircleSelf.Trace ℝ ℝ
  exact (ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := Reader)
    (F := Input →L[ℝ] CircleSelf.Trace) T (Q 0)).comp hQ

/-- The scattered field for a solved incident trace. This is literally the
two source fields used by the finite-array return map. -/
def solution (hs : 4 ≤ s) (Q : Space → Reader) (g : Space) (v : Input) : Field :=
  centerTwoLayers (IncidentWallBasis.y a gap_pos.le hs g) (diskSource 0 (a/2))
    (WallSolve.first gap_pos.le hs (input Q) g v)
    (WallSolve.second gap_pos.le hs (input Q) g v)

theorem solution_eq (hs : 4 ≤ s) (Q : Space → Reader) :
    solution hs Q = scattered hs (WallSolve.response gap_pos.le hs) Q := rfl

theorem solution_eq_layer (hs : 4 ≤ s) (Q : Space → Reader) (g : Space) (v : Input) :
    solution hs Q g v =
      WallSolve.layer gap s g (WallSolve.solve gap_pos.le hs (input Q) g v) := by
  rw [WallSolve.layer_eq gap_pos.le hs]
  rfl

theorem solution_at_base {D : ℝ} (hD : b < D) (hs : 4 ≤ s) {Q : Space → Reader}
    (hq : ∀ᶠ g in 𝓝 (0 : Space), ∀ v, CircleSelf.trace (Q g v) =ᵐ[logCircleMeasure]
      fun t => RegularInput.evaluate D v (IncidentWallBasis.y a gap_pos.le hs g t)) :
    solution hs Q 0 (RegularInput.base D) = 0 :=
  scattered_zero (a_lt_b.trans hD) hs (WallSolve.response gap_pos.le hs) hq

set_option maxHeartbeats 650000 in
theorem solution_variations {D : ℝ} (hD : b < D) (hs : 4 ≤ s) {Q : Space → Reader}
    (hQ : AnalyticAt ℝ Q 0)
    (hq : ∀ᶠ g in 𝓝 (0 : Space), ∀ v, CircleSelf.trace (Q g v) =ᵐ[logCircleMeasure]
      fun t => RegularInput.evaluate D v (IncidentWallBasis.y a gap_pos.le hs g t)) :
    Variations s (modes s (RegularInput.evaluate D) (solution hs Q)) (RegularInput.base D) := by
  rw [solution_eq]
  exact variations_regular (A := WallSolve.A gap_pos.le hs)
    (S := WallSolve.response gap_pos.le hs) (Q := Q) hD hs
    (WallSolve.A_analytic gap_pos.le hs) (WallSolve.A_zero gap_pos.le hs)
    (WallSolve.response_analytic gap_pos.le hs) hQ (WallSolve.A_response gap_pos.le hs) hq

set_option maxHeartbeats 650000 in
theorem solution_directions {D : ℝ} (hD : b < D) (hs : 4 ≤ s) {Q : Space → Reader}
    (hQ : AnalyticAt ℝ Q 0)
    (hq : ∀ᶠ g in 𝓝 (0 : Space), ∀ v, CircleSelf.trace (Q g v) =ᵐ[logCircleMeasure]
      fun t => RegularInput.evaluate D v (IncidentWallBasis.y a gap_pos.le hs g t)) :
    WallSolution.PhysicalDirections gap b C d R s
      (modes s (RegularInput.evaluate D) (solution hs Q)) (RegularInput.base D) :=
  physical_directions (u := modes s (RegularInput.evaluate D) (solution hs Q))
    (v₀ := RegularInput.base D) hs (solution_variations (Q := Q) hD hs hQ hq)


end FPW.WallObservation

