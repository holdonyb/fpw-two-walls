import FPW.StripAlgebra
import Mathlib.Analysis.Analytic.Constructions

/-!
# The real-strip Neumann inverse and the physical high modes

The coefficient is decoded at Sobolev order `s`, and the solution and outer
trace at order `s+1`. Every map uses the unscaled norm of `StripPacked`.
-/

noncomputable section

open Set Filter Topology
open scoped ENNReal ComplexConjugate

namespace FPW

abbrev StripEndpoint := lp (fun _ : ℤ => ℂ) 2

namespace StripPacked

variable {T : ℝ} {s : ℕ}

/-- Decoding the Sobolev-weighted endpoint coefficients. -/
def endpoint (s : ℕ) (z : StripEndpoint) (n : ℤ) : ℂ :=
  (stripBracket n ^ s)⁻¹ • z n

theorem endpoint_add (s : ℕ) (z w : StripEndpoint) :
    endpoint s (z + w) = fun n => endpoint s z n + endpoint s w n := by
  funext n
  change (stripBracket n ^ s)⁻¹ • (z n + w n) = _
  exact smul_add _ _ _

theorem endpoint_smul (s : ℕ) (c : ℂ) (z : StripEndpoint) :
    endpoint s (c • z) = fun n => c * endpoint s z n := by
  funext n
  change (stripBracket n ^ s)⁻¹ • (c • z n) = _
  exact smul_comm _ c _

theorem endpoint_column (s : ℕ) (z : StripEndpoint) (n : ℤ) :
    stripBracket n ^ s * ‖endpoint s z n‖ = ‖z n‖ := by
  unfold endpoint
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (stripBracket_nonneg n) _)),
    mul_inv_cancel_left₀ (pow_pos (stripBracket_pos' n) _).ne']

theorem endpoint_summable (s : ℕ) (z : StripEndpoint) :
    Summable (fun n => (stripBracket n ^ s * ‖endpoint s z n‖) ^ 2) := by
  simp only [endpoint_column]
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (memℓp_gen_iff (p := 2) (f := fun n => z n) (by norm_num)).mp (lp.memℓp z)

theorem endpoint_norm (s : ℕ) (z : StripEndpoint) :
    Real.sqrt (∑' n, (stripBracket n ^ s * ‖endpoint s z n‖) ^ 2) = ‖z‖ := by
  have h : ‖z‖ ^ 2 = ∑' n, ‖z n‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.norm_rpow_eq_tsum (p := 2) (by norm_num) z
  simp only [endpoint_column, ← h, Real.sqrt_sq (norm_nonneg z)]

private theorem lower_bound (hT : 0 < T) (s : ℕ) (U : StripPacked T) :
    stripB T s (raw (s + 1) U) ∧ stripBNorm T s (raw (s + 1) U) ≤ ‖U‖ := by
  have h := raw_mem hT (s + 1) U
  have hcol : ∀ n, stripColumn T s (raw (s + 1) U) n ≤
      1 * stripColumn T (s + 1) (raw (s + 1) U) n := by
    intro n
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (stripBracket_one_le n)
      (Nat.le_succ s)) (stripModeSup_nonneg hT _ (h.1 n))
  simpa only [one_mul, raw_norm hT] using
    stripB_bound hT zero_le_one h h.1 hcol

/-- Same coefficients with the order decreased from s+1 to s. -/
def lowerOrder (hT : 0 < T) (s : ℕ) : StripPacked T →L[ℂ] StripPacked T := by
  let L : StripPacked T →ₗ[ℂ] StripPacked T :=
    { toFun := fun U => pack hT (lower_bound hT s U).1
      map_add' := by
        intro U V
        apply raw_ext s
        intro n x hx
        rw [raw_pack _ _ _ hx, raw_add, raw_add, raw_pack _ _ _ hx, raw_pack _ _ _ hx]
      map_smul' := by
        intro c U
        apply raw_ext s
        intro n x hx
        rw [RingHom.id_apply, raw_pack _ _ _ hx, raw_smul, raw_smul, raw_pack _ _ _ hx] }
  refine L.mkContinuous 1 (fun U => ?_)
  change ‖pack hT (lower_bound hT s U).1‖ ≤ _
  rw [pack_norm, one_mul]
  exact (lower_bound hT s U).2

theorem raw_lowerOrder (hT : 0 < T) (s : ℕ) (U : StripPacked T)
    (n : ℤ) {x : ℝ} (hx : x ∈ Icc 0 T) :
    raw s (lowerOrder hT s U) n x = raw (s + 1) U n x :=
  raw_pack hT (lower_bound hT s U).1 n hx

/-- The actual high-mode Green operator maps order s to order s+1. -/
def green (hT : 0 < T) (s K : ℕ) : StripPacked T →L[ℂ] StripPacked T := by
  let H := fun U => stripHighGreen_gain hT K (raw_mem hT s U)
  let L : StripPacked T →ₗ[ℂ] StripPacked T :=
    { toFun := fun U => pack hT (H U).1
      map_add' := by
        intro U V
        apply raw_ext (s + 1)
        intro n x hx
        rw [raw_pack _ _ _ hx, raw_add, raw_pack _ _ _ hx, raw_pack _ _ _ hx]
        have he : raw s (U + V) = fun j y => raw s U j y + raw s V j y :=
          funext (fun j => funext (raw_add s U V j))
        rw [he]
        exact stripHighGreen_add hT K (raw_continuous s U) (raw_continuous s V) n x
      map_smul' := by
        intro c U
        apply raw_ext (s + 1)
        intro n x hx
        rw [RingHom.id_apply, raw_pack _ _ _ hx, raw_smul, raw_pack _ _ _ hx]
        have he : raw s (c • U) = fun j y => c * raw s U j y :=
          funext (fun j => funext (raw_smul s c U j))
        rw [he]
        exact stripHighGreen_smul T K c (raw s U) n x }
  refine L.mkContinuous T (fun U => ?_)
  change ‖pack hT (H U).1‖ ≤ _
  rw [pack_norm]
  exact (H U).2.trans_eq (by rw [raw_norm hT])

theorem raw_green (hT : 0 < T) (s K : ℕ) (U : StripPacked T)
    (n : ℤ) {x : ℝ} (hx : x ∈ Icc 0 T) :
    raw (s + 1) (green hT s K U) n x = stripHighGreen T K (raw s U) n x :=
  raw_pack hT (stripHighGreen_gain hT K (raw_mem hT s U)).1 n hx

theorem green_norm (hT : 0 < T) (s K : ℕ) : ‖green hT s K‖ ≤ T := by
  refine (green hT s K).opNorm_le_bound hT.le (fun U => ?_)
  have h := stripHighGreen_gain hT K (raw_mem hT s U)
  change ‖pack hT h.1‖ ≤ _
  rw [pack_norm]
  exact h.2.trans_eq (by rw [raw_norm hT])

/-- Harmonic lifting of the outer trace in the same Sobolev order. -/
def liftOuter (hT : 0 < T) (s K : ℕ) : StripEndpoint →L[ℂ] StripPacked T := by
  let H := fun z => stripHighLift_bound hT K (endpoint s z) (endpoint_summable s z)
  let L : StripEndpoint →ₗ[ℂ] StripPacked T :=
    { toFun := fun z => pack hT (H z).1
      map_add' := by
        intro z w
        apply raw_ext s
        intro n x hx
        rw [raw_pack _ _ _ hx, raw_add, raw_pack _ _ _ hx, raw_pack _ _ _ hx, endpoint_add]
        exact stripHighLift_add T K _ _ n x
      map_smul' := by
        intro c z
        apply raw_ext s
        intro n x hx
        rw [RingHom.id_apply, raw_pack _ _ _ hx, raw_smul, raw_pack _ _ _ hx, endpoint_smul]
        exact stripHighLift_smul T K c _ n x }
  refine L.mkContinuous 1 (fun z => ?_)
  change ‖pack hT (H z).1‖ ≤ _
  rw [pack_norm, one_mul]
  exact (H z).2.trans_eq (endpoint_norm s z)

theorem raw_liftOuter (hT : 0 < T) (s K : ℕ) (z : StripEndpoint)
    (n : ℤ) {x : ℝ} (hx : x ∈ Icc 0 T) :
    raw s (liftOuter hT s K z) n x = stripHighLift T K (endpoint s z) n x :=
  raw_pack hT (stripHighLift_bound hT K _ (endpoint_summable s z)).1 n hx

theorem liftOuter_norm (hT : 0 < T) (s K : ℕ) : ‖liftOuter hT s K‖ ≤ 1 := by
  refine (liftOuter hT s K).opNorm_le_bound zero_le_one (fun z => ?_)
  have h := stripHighLift_bound hT K _ (endpoint_summable s z)
  change ‖pack hT h.1‖ ≤ _
  rw [pack_norm, one_mul]
  exact h.2.trans_eq (endpoint_norm s z)

/-- Multiplication on coefficient families, continuous and real bilinear. -/
def mulReal (hT : 0 < T) (hs : 1 ≤ s) :
    StripPacked T →L[ℝ] StripPacked T →L[ℝ] StripPacked T :=
  (ContinuousLinearMap.restrictScalarsL ℂ (StripPacked T) (StripPacked T) ℝ ℝ).comp
    ((productCLM hT hs).restrictScalars ℝ)

/-- C ↦ G₍>₎ ∘ M_C on order s+1 columns, with C of order s. -/
def highOperator (hT : 0 < T) (hs : 1 ≤ s) (K : ℕ) :
    StripPacked T →L[ℝ] StripPacked T →L[ℝ] StripPacked T :=
  let comp := ContinuousLinearMap.compL ℝ (StripPacked T) (StripPacked T) (StripPacked T)
  (comp ((green hT s K).restrictScalars ℝ)).comp
    ((comp.flip ((lowerOrder hT s).restrictScalars ℝ)).comp (mulReal hT hs))

theorem highOperator_apply (hT : 0 < T) (hs : 1 ≤ s) (K : ℕ) (C U : StripPacked T) :
    highOperator hT hs K C U = green hT s K (product hT hs C (lowerOrder hT s U)) := rfl

theorem raw_highOperator (hT : 0 < T) (hs : 1 ≤ s) (K : ℕ) (C U : StripPacked T)
    (n : ℤ) {x : ℝ} (hx : x ∈ Icc 0 T) :
    raw (s + 1) (highOperator hT hs K C U) n x =
      stripHighGreen T K (stripAngularProduct (raw s C) (raw (s + 1) U)) n x := by
  rw [highOperator_apply, raw_green hT s K _ n hx]
  by_cases hn : K < n.natAbs
  · simp only [stripHighGreen, if_pos hn]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hT.le] at hy
    simp only [raw_product hT hs _ _ _ hy, raw_lowerOrder hT s U _ hy, stripAngularProduct]
  · simp [stripHighGreen, hn]

/-- The forcing term in equation (3), before the Neumann inverse. -/
def highSource (hT : 0 < T) (hs : 1 ≤ s) (K : ℕ)
    (C low : StripPacked T) (z : StripEndpoint) : StripPacked T :=
  liftOuter hT (s + 1) K z + highOperator hT hs K C low

/-- The inverse is evaluated on its open set of units below. -/
def highSolution (hT : 0 < T) (hs : 1 ≤ s) (K : ℕ)
    (C low : StripPacked T) (z : StripEndpoint) : StripPacked T :=
  Ring.inverse (1 - highOperator hT hs K C) (highSource hT hs K C low z)

/-- Actual Neumann series, convergent in the weighted column norm. -/
theorem highSolution_series (hT : 0 < T) (hs : 1 ≤ s) (K : ℕ)
    (C low : StripPacked T) (z : StripEndpoint) (h : ‖highOperator hT hs K C‖ < 1) :
    HasSum (fun j : ℕ => (highOperator hT hs K C ^ j) (highSource hT hs K C low z))
      (highSolution hT hs K C low z) := by
  exact (ContinuousLinearMap.apply ℝ (StripPacked T) (highSource hT hs K C low z)).hasSum
    (hasSum_geom_series_inverse _ h)

theorem highSolution_eq (hT : 0 < T) (hs : 1 ≤ s) (K : ℕ)
    (C low : StripPacked T) (z : StripEndpoint) (h : ‖highOperator hT hs K C‖ < 1) :
    highSolution hT hs K C low z =
      liftOuter hT (s + 1) K z + highOperator hT hs K C (low + highSolution hT hs K C low z) := by
  let A := highOperator hT hs K C
  let b := highSource hT hs K C low z
  have he := DFunLike.congr_fun (Ring.mul_inverse_cancel (1 - A)
    (isUnit_one_sub_of_norm_lt_one (x := A) h)) b
  rw [mul_apply_eq_comp, sub_apply,
    one_apply_eq_self, one_apply_eq_self, sub_eq_iff_eq_add] at he
  rw [map_add, ← add_assoc]
  exact he

theorem highSolution_unique (hT : 0 < T) (hs : 1 ≤ s) (K : ℕ)
    (C low : StripPacked T) (z : StripEndpoint) (h : ‖highOperator hT hs K C‖ < 1) :
    ∃! W : StripPacked T,
      W = liftOuter hT (s + 1) K z + highOperator hT hs K C (low + W) := by
  refine ⟨_, highSolution_eq hT hs K C low z h, ?_⟩
  intro W hW
  let A := highOperator hT hs K C
  have hw : (1 - A) W = highSource hT hs K C low z := by
    rw [sub_apply, one_apply_eq_self, sub_eq_iff_eq_add]
    rw [map_add, ← add_assoc] at hW
    exact hW
  have he := DFunLike.congr_fun (Ring.inverse_mul_cancel (1 - A)
    (isUnit_one_sub_of_norm_lt_one (x := A) h)) W
  rw [mul_apply_eq_comp, hw, one_apply_eq_self] at he
  exact he.symm

/-- Norm bound on the smaller open operator ball used for the physical branch. -/
theorem highSolution_bound (hT : 0 < T) (hs : 1 ≤ s) (K : ℕ)
    (C low : StripPacked T) (z : StripEndpoint) (h : ‖highOperator hT hs K C‖ < 1 / 2) :
    ‖highSolution hT hs K C low z‖ ≤ 2 * ‖z‖ + ‖low‖ := by
  let W := highSolution hT hs K C low z
  let A := highOperator hT hs K C
  let B := liftOuter hT (s + 1) K
  have hb : ‖B z‖ ≤ ‖z‖ := (B.le_opNorm z).trans
    (mul_le_of_le_one_left (norm_nonneg z) (liftOuter_norm hT _ _))
  have ha : ‖A (low + W)‖ ≤ (1 / 2 : ℝ) * (‖low‖ + ‖W‖) :=
    (A.le_opNorm _).trans (mul_le_mul h.le (norm_add_le _ _) (norm_nonneg _) (by norm_num))
  have hi : ‖W‖ ≤ ‖B z‖ + ‖A (low + W)‖ :=
    (congrArg norm (highSolution_eq hT hs K C low z (by linarith))).le.trans
      (norm_add_le _ _)
  change ‖W‖ ≤ _
  linarith

section Analytic

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P}

private theorem analytic_apply {A : P → StripPacked T →L[ℝ] StripPacked T}
    {u : P → StripPacked T} (hA : AnalyticAt ℝ A p) (hu : AnalyticAt ℝ u p) :
    AnalyticAt ℝ (fun q => A q (u q)) p :=
  ((ContinuousLinearMap.apply ℝ (StripPacked T)).analyticAt_bilinear _).comp₂ hu hA

/-- The real analytic dependence of the inverse holds jointly for the
coefficient, low modes and the outer data, and along arbitrary analytic families. -/
theorem highSolution_analyticAt (hT : 0 < T) (hs : 1 ≤ s) (K : ℕ)
    {C low : P → StripPacked T} {z : P → StripEndpoint}
    (hC : AnalyticAt ℝ C p) (hl : AnalyticAt ℝ low p) (hz : AnalyticAt ℝ z p)
    (h : ‖highOperator hT hs K (C p)‖ < 1) :
    AnalyticAt ℝ (fun q => highSolution hT hs K (C q) (low q) (z q)) p := by
  let A := fun q => highOperator hT hs K (C q)
  have hA' : AnalyticAt ℝ (fun q => highOperator hT hs K q) (C p) := by
    exact ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := StripPacked T)
      (F := StripPacked T →L[ℝ] StripPacked T) (highOperator hT hs K) (C p)
  have hA : AnalyticAt ℝ A p := hA'.comp hC
  have hB : AnalyticAt ℝ (fun q => liftOuter hT (s + 1) K (z q)) p :=
    (((liftOuter hT (s + 1) K).restrictScalars ℝ).analyticAt _).comp hz
  have hI : AnalyticAt ℝ Ring.inverse (1 - A p) := by
    exact analyticAt_inverse (𝕜 := ℝ) (A := StripPacked T →L[ℝ] StripPacked T)
      (Units.oneSub (A p) h)
  have hsub : AnalyticAt ℝ (fun q => 1 - A q) p :=
    (analyticAt_const (v := (1 : StripPacked T →L[ℝ] StripPacked T))).sub hA
  have hIA : AnalyticAt ℝ (fun q => Ring.inverse (1 - A q)) p :=
    AnalyticAt.comp (f := fun q => 1 - A q) hI hsub
  exact analytic_apply hIA (hB.add (analytic_apply hA hl))

set_option maxHeartbeats 550000 in
theorem highSolution_joint_analyticAt (hT : 0 < T) (hs : 1 ≤ s) (K : ℕ)
    (p : StripPacked T × StripPacked T × StripEndpoint)
    (hp : ‖highOperator hT hs K p.1‖ < 1) :
    AnalyticAt ℝ (fun q : StripPacked T × StripPacked T × StripEndpoint =>
      highSolution hT hs K q.1 q.2.1 q.2.2) p := by
  have htail := (ContinuousLinearMap.snd ℝ (StripPacked T) (StripPacked T × StripEndpoint)).analyticAt p
  have hfirst := (ContinuousLinearMap.fst ℝ (StripPacked T) (StripPacked T × StripEndpoint)).analyticAt p
  have hsecond := ((ContinuousLinearMap.fst ℝ (StripPacked T) StripEndpoint).analyticAt p.2).comp htail
  have hthird := ((ContinuousLinearMap.snd ℝ (StripPacked T) StripEndpoint).analyticAt p.2).comp htail
  exact highSolution_analyticAt hT hs K hfirst hsecond hthird hp

end Analytic

/-- Agreement of kernels is needed only on the real strip. -/
private theorem green_congr (hT : 0 < T) (K : ℕ) {f g : ℤ → ℝ → ℂ}
    (h : ∀ n, EqOn (f n) (g n) (Icc 0 T)) (n : ℤ) (x : ℝ) :
    stripHighGreen T K f n x = stripHighGreen T K g n x := by
  by_cases hn : K < n.natAbs
  · simp only [stripHighGreen, if_pos hn]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hT.le] at hy
    simp only [h n hy]
  · simp [stripHighGreen, hn]

/-- In the axisymmetric base case the multiplication and Green operators
preserve order s+1, giving a norm that decays as K grows. -/
theorem highOperator_radial (hT : 0 < T) (hs : 1 ≤ s) (K : ℕ)
    (C : StripPacked T) {c : ℝ → ℝ} {B : ℝ}
    (hc : ContinuousOn c (Icc 0 T)) (hb : ∀ x ∈ Icc 0 T, |c x| ≤ B)
    (hbase : ∀ n, ∀ x ∈ Icc 0 T, raw s C n x = if n = 0 then ↑(c x) else 0) :
    ‖highOperator hT hs K C‖ ≤ T * B / (2 * ((K : ℝ) + 1)) := by
  have hB := (abs_nonneg _).trans (hb 0 (left_mem_Icc.mpr hT.le))
  refine (highOperator hT hs K C).opNorm_le_bound (by positivity) ?_
  intro U
  have hco : ∀ n, EqOn (stripAngularProduct (raw s C) (raw (s + 1) U) n)
      (stripRadial c (raw (s + 1) U) n) (Icc 0 T) := by
    intro n x hx
    unfold stripAngularProduct stripRadial
    rw [tsum_eq_single 0]
    · simp [hbase _ _ hx, Complex.real_smul]
    · intro k hk
      simp [hbase _ _ hx, hk]
  have h := stripHighGreen_radial hT K hc hb (raw_mem hT (s + 1) U)
  have he : highOperator hT hs K C U = pack hT h.1 := by
    apply raw_ext (s + 1)
    intro n x hx
    rw [raw_highOperator hT hs K C U n hx, raw_pack _ _ _ hx]
    exact green_congr hT K hco n x
  rw [he, pack_norm]
  exact h.2.trans_eq (by rw [raw_norm hT])

/-- One cutoff works both for the weighted inverse and for the real
unweighted comparison. -/
structure Admissible (hT : 0 < T) (hs : 1 ≤ s) (K : ℕ) (C : StripPacked T) : Prop where
  small : ‖highOperator hT hs K C‖ < 1 / 2
  comparison : (∑' j, stripMajorant T (raw s C) j) ^ 2 < ((K : ℝ) + 1) ^ 4

theorem radial_neighborhood (hT : 0 < T) (hs : 1 ≤ s)
    (C₀ : StripPacked T) {c : ℝ → ℝ} {B : ℝ}
    (hc : ContinuousOn c (Icc 0 T)) (hb : ∀ x ∈ Icc 0 T, |c x| ≤ B)
    (hbase : ∀ n, ∀ x ∈ Icc 0 T, raw s C₀ n x = if n = 0 then ↑(c x) else 0) :
    ∃ (K : ℕ) (r : ℝ), 0 < r ∧ ∀ C ∈ Metric.ball C₀ r, Admissible hT hs K C := by
  have hB := (abs_nonneg _).trans (hb 0 (left_mem_Icc.mpr hT.le))
  obtain ⟨K, hK, hu⟩ := strip_uniform_cutoff hT hB (‖C₀‖ + 1)
  have hA := (highOperator_radial hT hs K C₀ hc hb hbase).trans_lt hK
  have hAcont : ContinuousAt (fun V => highOperator hT hs K V) C₀ :=
    (highOperator hT hs K).continuous.continuousAt
  have hcont : ContinuousAt (fun V => ‖highOperator hT hs K V‖) C₀ :=
    ContinuousAt.norm (E := StripPacked T →L[ℝ] StripPacked T) hAcont
  have hsmall : ∀ᶠ C in 𝓝 C₀, ‖highOperator hT hs K C‖ < 1 / 2 :=
    hcont.eventually_lt (g := fun _ => (1 / 2 : ℝ)) continuousAt_const
      (hA.trans (by norm_num))
  have hnorm : ∀ᶠ C in 𝓝 C₀, ‖C‖ < ‖C₀‖ + 1 :=
    ContinuousAt.eventually_lt (f := fun V : StripPacked T => ‖V‖)
      (g := fun _ => ‖C₀‖ + 1) (x₀ := C₀) continuous_norm.continuousAt continuousAt_const
      (lt_add_one _)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hsmall.and hnorm)
  refine ⟨K, r, hr, ?_⟩
  intro C hC
  obtain ⟨h1, h2⟩ := hball (Metric.mem_ball.mp hC)
  exact ⟨h1, hu s hs _ (raw_mem hT s C) (by rw [raw_norm hT]; exact h2.le)⟩

/-- Recover the complete column by adding the measured low modes. -/
def solution (hT : 0 < T) (hs : 1 ≤ s) (K : ℕ)
    (C low : StripPacked T) (z : StripEndpoint) : StripPacked T :=
  low + highSolution hT hs K C low z

theorem solution_analyticAt {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P}
    (hT : 0 < T) (hs : 1 ≤ s) (K : ℕ)
    {C low : P → StripPacked T} {z : P → StripEndpoint}
    (hC : AnalyticAt ℝ C p) (hl : AnalyticAt ℝ low p) (hz : AnalyticAt ℝ z p)
    (h : Admissible hT hs K (C p)) :
    AnalyticAt ℝ (fun q => solution hT hs K (C q) (low q) (z q)) p :=
  hl.add (highSolution_analyticAt hT hs K hC hl hz (h.small.trans (by norm_num)))

/-- The decoded inverse solves the integral equation for the original
unpacked source, low modes and outer values on the closed strip. -/
theorem highSolution_raw (hT : 0 < T) (hs : 1 ≤ s) (K : ℕ)
    (C low : StripPacked T) (z : StripEndpoint) (h : Admissible hT hs K C)
    {c l : ℤ → ℝ → ℂ} {b : ℤ → ℂ}
    (hc : ∀ n, EqOn (raw s C n) (c n) (Icc 0 T))
    (hl : ∀ n, EqOn (raw (s + 1) low n) (l n) (Icc 0 T))
    (hz : endpoint (s + 1) z = b) :
    ∀ n, EqOn (raw (s + 1) (highSolution hT hs K C low z) n)
      (stripHighRHS T K b (stripAngularProduct c
        (fun j y => l j y + raw (s + 1) (highSolution hT hs K C low z) j y)) n) (Icc 0 T) := by
  let W := highSolution hT hs K C low z
  have he : W = liftOuter hT (s + 1) K z + highOperator hT hs K C (low + W) :=
    highSolution_eq hT hs K C low z (h.small.trans (by norm_num))
  intro n x hx
  refine (congrArg (fun V => raw (s + 1) V n x) he).trans ?_
  rw [raw_add, raw_liftOuter hT _ _ _ _ hx, hz, raw_highOperator hT hs _ _ _ _ hx]
  unfold stripHighRHS
  apply congrArg (_ + ·)
  apply green_congr hT K
  intro j y hy
  unfold stripAngularProduct
  apply tsum_congr
  intro k
  rw [hc k hy, raw_add, hl _ hy]

/-- The constructed analytic solution equals the real physical column.
Only the real one-dimensional ODE and unweighted energy are used on u. -/
theorem solution_recover (hT : 0 < T) (hs : 1 ≤ s) (K : ℕ)
    (C low : StripPacked T) (z : StripEndpoint) (h : Admissible hT hs K C)
    {u du : ℤ → ℝ → ℂ} (hu : stripUniformSq T u)
    (hl : ∀ n, EqOn (raw (s + 1) low n) (stripLower K u n) (Icc 0 T))
    (hz : endpoint (s + 1) z = fun j => u j T)
    (h0 : ∀ n, u n 0 = 0)
    (hu' : ∀ n : ℤ, K < n.natAbs → ∀ x ∈ Ioo 0 T, HasDerivAt (u n) (du n x) x)
    (hdu : ∀ n : ℤ, K < n.natAbs → ∀ x ∈ Ioo 0 T,
      HasDerivAt (du n) (stripFreq n ^ 2 • u n x -
        stripAngularProduct (raw s C) u n x) x) :
    stripB T (s + 1) u ∧
      ∀ n, EqOn (raw (s + 1) (solution hT hs K C low z) n) (u n) (Icc 0 T) := by
  have he := highSolution_raw hT hs K C low z h (c := raw s C)
    (fun _ _ _ => rfl) hl hz
  obtain ⟨hm, hi⟩ := strip_recover_band hT K hs (raw_mem hT s C) hu h.comparison h0 hu' hdu
    (raw_mem hT (s + 1) (highSolution hT hs K C low z)) he
  refine ⟨hm, ?_⟩
  intro n x hx
  rw [solution, raw_add, hl n hx, ← hi n hx]
  by_cases hn : K < n.natAbs <;> simp [stripLower, stripUpper, hn]

/-! ### The conformal family in packed coordinates -/

/-- Decode a Laurent perturbation with both end weights. The analytic
construction works before restriction to the real zero-frequency slice. -/
def shapeCoeff (T : ℝ) (q : ℕ) (g : StripEndpoint) (n : ℤ) : ℂ :=
  (shapeWeight T q n)⁻¹ • g n

theorem shapeCoeff_add (T : ℝ) (q : ℕ) (g h : StripEndpoint) (n : ℤ) :
    shapeCoeff T q (g + h) n = shapeCoeff T q g n + shapeCoeff T q h n :=
  smul_add _ (g n) (h n)

theorem shapeCoeff_smul (T : ℝ) (q : ℕ) (r : ℂ) (g : StripEndpoint) (n : ℤ) :
    shapeCoeff T q (r • g) n = r * shapeCoeff T q g n :=
  smul_comm (shapeWeight T q n)⁻¹ r (g n)

theorem shapeCoeff_zero (T : ℝ) (q : ℕ) : shapeCoeff T q 0 = 0 := by
  funext n
  simp [shapeCoeff]

theorem shapeCoeff_column (T : ℝ) (q : ℕ) (g : StripEndpoint) (n : ℤ) :
    shapeWeight T q n * ‖shapeCoeff T q g n‖ = ‖g n‖ := by
  have hp : 0 < shapeWeight T q n := by
    unfold shapeWeight
    have h := stripBracket_pos' n
    positivity
  unfold shapeCoeff
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), mul_inv_cancel_left₀ hp.ne']

theorem shapeCoeff_data (T : ℝ) (q : ℕ) (g : StripEndpoint) :
    shapeData T q (shapeCoeff T q g) := by
  unfold shapeData
  simp only [shapeCoeff_column]
  simpa only [endpoint_column] using endpoint_summable q g

theorem shapeCoeff_size (T : ℝ) (q : ℕ) (g : StripEndpoint) :
    shapeSize T q (shapeCoeff T q g) = ‖g‖ := by
  simp only [shapeSize, shapeCoeff_column]
  simpa only [endpoint_column] using endpoint_norm q g

/-- Continuous linear part of the differentiated Laurent series. -/
def laurent (hT : 0 < T) (s : ℕ) (a : ℝ) : StripEndpoint →L[ℂ] StripPacked T := by
  let H := fun g => stripLaurentD_bound hT a (shapeCoeff_data T (s + 1) g)
  let L : StripEndpoint →ₗ[ℂ] StripPacked T :=
    { toFun := fun g => pack hT (H g).1
      map_add' := by
        intro g h
        apply raw_ext s
        intro n x hx
        rw [raw_pack _ _ _ hx, raw_add, raw_pack _ _ _ hx, raw_pack _ _ _ hx]
        simp only [stripLaurentD, shapeCoeff_add, smul_add]
      map_smul' := by
        intro r g
        apply raw_ext s
        intro n x hx
        rw [RingHom.id_apply, raw_pack _ _ _ hx, raw_smul, raw_pack _ _ _ hx]
        simp only [stripLaurentD, shapeCoeff_smul]
        exact smul_comm _ r _ }
  refine L.mkContinuous (|a| * 2 ^ (s + 1) * Real.exp T) (fun g => ?_)
  change ‖pack hT (H g).1‖ ≤ _
  rw [pack_norm]
  exact (H g).2.trans_eq (by rw [shapeCoeff_size])

def derivativeBase (hT : 0 < T) (s : ℕ) (a : ℝ) : StripPacked T :=
  pack hT (stripPprime_bound hT a (shapeCoeff_data T (s + 1) 0)).1

def derivativeColumn (hT : 0 < T) (s : ℕ) (a : ℝ) (g : StripEndpoint) : StripPacked T :=
  derivativeBase hT s a + laurent hT s a g

theorem raw_derivativeColumn (hT : 0 < T) (s : ℕ) (a : ℝ) (g : StripEndpoint)
    (n : ℤ) {x : ℝ} (hx : x ∈ Icc 0 T) :
    raw s (derivativeColumn hT s a g) n x =
      stripPprime a (shapeCoeff T (s + 1) g) n x := by
  have hL : raw s (laurent hT s a g) n x =
      stripLaurentD a (shapeCoeff T (s + 1) g) n x :=
    raw_pack hT (stripLaurentD_bound hT a (shapeCoeff_data T (s + 1) g)).1 n hx
  rw [derivativeColumn, raw_add, derivativeBase, raw_pack _ _ _ hx,
    shapeCoeff_zero, hL, ← stripPprime_sub, Pi.sub_apply, Pi.sub_apply, add_sub_cancel]

theorem raw_real_smul (s : ℕ) (r : ℝ) (U : StripPacked T) (n : ℤ) (x : ℝ) :
    raw s (r • U) n x = r • raw s U n x := by
  by_cases hx : x ∈ Icc 0 T
  · rw [raw_at _ _ _ hx, raw_at _ _ _ hx]
    exact smul_comm _ r _
  · simp [raw, hx]

/-- Conjugation uses simultaneous reversal of the integer frequencies. -/
def conjugateColumn (hT : 0 < T) (s : ℕ) : StripPacked T →L[ℝ] StripPacked T := by
  let H := fun U => stripConjugate_isometry (raw_mem hT s U)
  let L : StripPacked T →ₗ[ℝ] StripPacked T :=
    { toFun := fun U => pack hT (H U).1
      map_add' := by
        intro U V
        apply raw_ext s
        intro n x hx
        rw [raw_pack _ _ _ hx, raw_add, raw_pack _ _ _ hx, raw_pack _ _ _ hx]
        simp only [stripConjugate, raw_add, map_add]
      map_smul' := by
        intro r U
        apply raw_ext s
        intro n x hx
        rw [RingHom.id_apply, raw_pack _ _ _ hx, raw_real_smul, raw_pack _ _ _ hx]
        simp [stripConjugate, raw_real_smul, Complex.real_smul] }
  refine L.mkContinuous 1 (fun U => ?_)
  change ‖pack hT (H U).1‖ ≤ _
  rw [pack_norm, (H U).2, raw_norm hT, one_mul]

theorem raw_conjugateColumn (hT : 0 < T) (s : ℕ) (U : StripPacked T)
    (n : ℤ) {x : ℝ} (hx : x ∈ Icc 0 T) :
    raw s (conjugateColumn hT s U) n x = conj (raw s U (-n) x) :=
  raw_pack hT (stripConjugate_isometry (raw_mem hT s U)).1 n hx

/-- The actual conformal coefficient |P′|². -/
def potential (hT : 0 < T) (hs : 1 ≤ s) (a : ℝ) (g : StripEndpoint) : StripPacked T :=
  let D := derivativeColumn hT s a g
  mulReal hT hs D (conjugateColumn hT s D)

theorem raw_potential (hT : 0 < T) (hs : 1 ≤ s) (a : ℝ) (g : StripEndpoint)
    (n : ℤ) {x : ℝ} (hx : x ∈ Icc 0 T) :
    raw s (potential hT hs a g) n x =
      stripPotential a (shapeCoeff T (s + 1) g) n x := by
  let D := derivativeColumn hT s a g
  change raw s (product hT hs D (conjugateColumn hT s D)) n x = _
  rw [raw_product hT hs _ _ _ hx]
  simp only [raw_conjugateColumn hT _ _ _ hx, D, raw_derivativeColumn hT s a g _ hx,
    stripPotential, stripProduct, stripConjugate]

theorem potential_analyticAt (hT : 0 < T) (hs : 1 ≤ s) (a : ℝ) (g : StripEndpoint) :
    AnalyticAt ℝ (potential hT hs a) g := by
  have hd : AnalyticAt ℝ (derivativeColumn hT s a) g :=
    analyticAt_const.add (((laurent hT s a).restrictScalars ℝ).analyticAt g)
  have hc := ((conjugateColumn hT s).analyticAt _).comp hd
  exact ((mulReal hT hs).analyticAt_bilinear _).comp₂ hd hc

theorem raw_potential_zero (hT : 0 < T) (hs : 1 ≤ s) (a : ℝ)
    (n : ℤ) {x : ℝ} (hx : x ∈ Icc 0 T) :
    raw s (potential hT hs a 0) n x =
      if n = 0 then ↑(a ^ 2 * Real.exp (2 * x)) else 0 := by
  have hp : ∀ k : ℤ, stripPprime a 0 k x =
      if k = 1 then ↑(a * Real.exp x) else 0 := by
    intro k
    by_cases hk : k = 1
    · subst k
      simp [stripPprime, stripLaurentD, Complex.real_smul]
    · have hk' : k - 1 ≠ 0 := sub_ne_zero.mpr hk
      simp [stripPprime, stripLaurentD, hk', hk]
  rw [raw_potential hT hs a _ n hx, shapeCoeff_zero, stripPotential, stripProduct,
    tsum_eq_single (1 : ℤ)]
  · by_cases hn : n = 0
    · subst n
      simp [stripConjugate, hp, two_mul, Real.exp_add, pow_two, -Complex.ofReal_exp]
      ring
    · simp [stripConjugate, hp, hn]
  · intro j hj
    rw [hp, if_neg hj, zero_mul]

/-- One cutoff and one positive shape radius give both required estimates
for the conformal potentials of every shape in the ball. -/
theorem potential_neighborhood (hT : 0 < T) (hs : 1 ≤ s) (a : ℝ) :
    ∃ (K : ℕ) (r : ℝ), 0 < r ∧ ∀ g : StripEndpoint, ‖g‖ < r →
      Admissible hT hs K (potential hT hs a g) := by
  let c := fun x : ℝ => a ^ 2 * Real.exp (2 * x)
  have hb : ∀ x ∈ Icc 0 T, |c x| ≤ a ^ 2 * Real.exp (2 * T) := by
    intro x hx
    rw [abs_of_nonneg (show 0 ≤ c x by unfold c; positivity)]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 (by norm_num))) (sq_nonneg _)
  obtain ⟨K, r, hr, hball⟩ := radial_neighborhood hT hs (potential hT hs a 0)
    (c := c) (by unfold c; fun_prop) hb (fun n _ hx => raw_potential_zero hT hs a n hx)
  have hmem : ∀ᶠ g in 𝓝 (0 : StripEndpoint),
      potential hT hs a g ∈ Metric.ball (potential hT hs a 0) r :=
    (potential_analyticAt hT hs a 0).continuousAt
      (Metric.ball_mem_nhds (potential hT hs a 0) hr)
  obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff.mp hmem
  refine ⟨K, δ, hδ, fun g hg => hball _ (hsmall ?_)⟩
  rwa [dist_zero_right]

/-- The physical family, in the same packed coordinates used for the
trace and residual maps. -/
def shapeSolution (hT : 0 < T) (hs : 1 ≤ s) (K : ℕ) (a : ℝ)
    (g : StripEndpoint) (low : StripPacked T) (z : StripEndpoint) : StripPacked T :=
  solution hT hs K (potential hT hs a g) low z

theorem shapeSolution_analyticAt {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P}
    (hT : 0 < T) (hs : 1 ≤ s) (K : ℕ) (a : ℝ)
    {g z : P → StripEndpoint} {low : P → StripPacked T}
    (hg : AnalyticAt ℝ g p) (hl : AnalyticAt ℝ low p) (hz : AnalyticAt ℝ z p)
    (h : Admissible hT hs K (potential hT hs a (g p))) :
    AnalyticAt ℝ (fun q => shapeSolution hT hs K a (g q) (low q) (z q)) p :=
  solution_analyticAt hT hs K ((potential_analyticAt hT hs a _).comp hg) hl hz h

theorem shapeSolution_recover (hT : 0 < T) (hs : 1 ≤ s) (K : ℕ) (a : ℝ)
    (g : StripEndpoint) (low : StripPacked T) (z : StripEndpoint)
    (h : Admissible hT hs K (potential hT hs a g))
    {u du : ℤ → ℝ → ℂ} (hu : stripUniformSq T u)
    (hl : ∀ n, EqOn (raw (s + 1) low n) (stripLower K u n) (Icc 0 T))
    (hz : endpoint (s + 1) z = fun j => u j T)
    (h0 : ∀ n, u n 0 = 0)
    (hu' : ∀ n : ℤ, K < n.natAbs → ∀ x ∈ Ioo 0 T, HasDerivAt (u n) (du n x) x)
    (hdu : ∀ n : ℤ, K < n.natAbs → ∀ x ∈ Ioo 0 T,
      HasDerivAt (du n) (stripFreq n ^ 2 • u n x -
        stripAngularProduct (stripPotential a (shapeCoeff T (s + 1) g)) u n x) x) :
    stripB T (s + 1) u ∧
      ∀ n, EqOn (raw (s + 1) (shapeSolution hT hs K a g low z) n) (u n) (Icc 0 T) := by
  refine solution_recover hT hs K (potential hT hs a g) low z h hu hl hz h0 hu' ?_
  intro n hn x hx
  unfold stripAngularProduct
  simp only [raw_potential hT hs a g _ (Ioo_subset_Icc_self hx)]
  exact hdu n hn x hx

/-- Any physical low modes can be stored in the reconstruction domain. -/
def packLow (hT : 0 < T) (q K : ℕ) {u : ℤ → ℝ → ℂ}
    (hu : ∀ n, ContinuousOn (u n) (Icc 0 T)) : StripPacked T :=
  pack hT (stripLower_mem hT K q hu)

theorem raw_packLow (hT : 0 < T) (q K : ℕ) {u : ℤ → ℝ → ℂ}
    (hu : ∀ n, ContinuousOn (u n) (Icc 0 T)) (n : ℤ) :
    EqOn (raw q (packLow hT q K hu) n) (stripLower K u n) (Icc 0 T) :=
  fun _ hx => raw_pack hT (stripLower_mem hT K q hu) n hx

def packEnd (q : ℕ) {z : ℤ → ℂ}
    (hz : Summable (fun n => (stripBracket n ^ q * ‖z n‖) ^ 2)) : StripEndpoint := by
  refine ⟨fun n => stripBracket n ^ q • z n, ?_⟩
  apply (memℓp_gen_iff (p := 2) (by norm_num)).mpr
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul,
    Real.norm_of_nonneg (pow_nonneg (stripBracket_nonneg _) _)] using hz

theorem endpoint_packEnd (q : ℕ) {z : ℤ → ℂ}
    (hz : Summable (fun n => (stripBracket n ^ q * ‖z n‖) ^ 2)) :
    endpoint q (packEnd q hz) = z := by
  funext n
  exact inv_smul_smul₀ (pow_pos (stripBracket_pos' n) q).ne' (z n)

def packShape {g : ℤ → ℂ} (hg : shapeData T s g) : StripEndpoint := by
  refine ⟨fun n => shapeWeight T s n • g n, ?_⟩
  apply (memℓp_gen_iff (p := 2) (by norm_num)).mpr
  have hp : ∀ n, 0 ≤ shapeWeight T s n :=
    fun n => mul_nonneg (pow_nonneg (stripBracket_nonneg n) _) (Real.sqrt_nonneg _)
  simpa only [shapeData, ENNReal.toReal_ofNat, Real.rpow_two, norm_smul,
    Real.norm_of_nonneg (hp _)] using hg

theorem shapeCoeff_packShape {g : ℤ → ℂ} (hg : shapeData T s g) :
    shapeCoeff T s (packShape hg) = g := by
  funext n
  have hp : 0 < shapeWeight T s n := by
    unfold shapeWeight
    have h := stripBracket_pos' n
    positivity
  exact inv_smul_smul₀ hp.ne' (g n)

theorem packShape_norm {g : ℤ → ℂ} (hg : shapeData T s g) :
    ‖packShape hg‖ = shapeSize T s g := by
  rw [← shapeCoeff_size T s (packShape hg), shapeCoeff_packShape]

set_option maxHeartbeats 550000 in
/-- A uniform analytic family on an open shape ball. All outer traces and
all supplied low columns are allowed for the same K. -/
theorem shapeSolution_joint (hT : 0 < T) (hs : 1 ≤ s) (a : ℝ) :
    ∃ (K : ℕ) (r : ℝ), 0 < r ∧
      (∀ g : StripEndpoint, ‖g‖ < r → Admissible hT hs K (potential hT hs a g)) ∧
      AnalyticOnNhd ℝ (fun p : StripEndpoint × StripPacked T × StripEndpoint =>
        shapeSolution hT hs K a p.1 p.2.1 p.2.2) {p | ‖p.1‖ < r} := by
  obtain ⟨K, r, hr, hball⟩ := potential_neighborhood hT hs a
  refine ⟨K, r, hr, hball, ?_⟩
  intro p hp
  have htail := (ContinuousLinearMap.snd ℝ StripEndpoint (StripPacked T × StripEndpoint)).analyticAt p
  have hfirst := (ContinuousLinearMap.fst ℝ StripEndpoint (StripPacked T × StripEndpoint)).analyticAt p
  have hsecond := ((ContinuousLinearMap.fst ℝ (StripPacked T) StripEndpoint).analyticAt p.2).comp htail
  have hthird := ((ContinuousLinearMap.snd ℝ (StripPacked T) StripEndpoint).analyticAt p.2).comp htail
  exact shapeSolution_analyticAt hT hs K a hfirst hsecond hthird (hball p.1 hp)

/-- Starting only from unweighted real-column energy, outer Sobolev data
and the physical ODE, obtain the full weighted space and the exact solution.
In particular, the weighted fixed point is constructed inside the proof. -/
theorem physical_strip_recovery (hT : 0 < T) (hs : 1 ≤ s) (a : ℝ) :
    ∃ (K : ℕ) (r : ℝ), 0 < r ∧
      ∀ {g : ℤ → ℂ} (hg : shapeData T (s + 1) g), shapeSize T (s + 1) g < r →
      ∀ {u du : ℤ → ℝ → ℂ} (hc : ∀ n, ContinuousOn (u n) (Icc 0 T))
      (hz : Summable (fun n => (stripBracket n ^ (s + 1) * ‖u n T‖) ^ 2)),
      (∀ n, IntervalIntegrable (du n) MeasureTheory.volume 0 T) →
      (∀ n, IntervalIntegrable (fun t => ‖du n t‖ ^ 2) MeasureTheory.volume 0 T) →
      (∀ n, ∀ x ∈ Icc 0 T, u n x = ∫ t in (0 : ℝ)..x, du n t) →
      Summable (fun n => stripMass T (du n)) →
      (∀ n : ℤ, K < n.natAbs → ∀ x ∈ Ioo 0 T, HasDerivAt (u n) (du n x) x) →
      (∀ n : ℤ, K < n.natAbs → ∀ x ∈ Ioo 0 T,
        HasDerivAt (du n) (stripFreq n ^ 2 • u n x -
          stripAngularProduct (stripPotential a g) u n x) x) →
      stripB T (s + 1) u ∧
        ∀ n, EqOn (raw (s + 1) (shapeSolution hT hs K a (packShape hg)
          (packLow hT (s + 1) K hc) (packEnd (s + 1) (z := fun n => u n T) hz)) n)
          (u n) (Icc 0 T) := by
  obtain ⟨K, r, hr, hball⟩ := potential_neighborhood hT hs a
  refine ⟨K, r, hr, ?_⟩
  intro g hg hgsmall u du hc hz hd hd2 hprim henergy hu' hdu
  have hu := stripUniformSq_of_primitive hT hc hd hd2 hprim henergy
  have h0 : ∀ n, u n 0 = 0 := by
    intro n
    rw [hprim n 0 (left_mem_Icc.mpr hT.le)]
    simp
  have h := hball (packShape hg) (by rwa [packShape_norm])
  refine shapeSolution_recover hT hs K a (packShape hg) _ _ h hu
    (raw_packLow hT (s + 1) K hc) (endpoint_packEnd _ _) h0 hu' ?_
  rw [shapeCoeff_packShape]
  exact hdu

/-! ### Comparison from a bounded physical field

The source is continuous by uniform convergence. The estimates below
do not require prescribed derivatives at either end of the real interval.
-/

/-- Extend any primitive of a continuous right hand side from the open
interval to the closed interval. This includes the derivative of the zero mode. -/
theorem extend_mode_derivative {T : ℝ} (hT : 0 < T) {v f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 T)) (hv : ∀ x ∈ Ioo 0 T, HasDerivAt v (f x) x) :
    ∃ w : ℝ → ℂ, ContinuousOn w (Icc 0 T) ∧ EqOn w v (Ioo 0 T) := by
  let g := f ∘ (fun x => max 0 (min T x))
  have hg : Continuous g :=
    hf.comp_continuous (by fun_prop)
      (fun x => ⟨le_max_left _ _, max_le hT.le (min_le_left _ _)⟩)
  have he : EqOn g f (Icc 0 T) := by
    intro x hx
    simp only [g, Function.comp_apply, min_eq_right hx.2, max_eq_right hx.1]
  let w := fun x => v (T / 2) + ∫ t in (T / 2)..x, g t
  have hd : ∀ x, HasDerivAt w (g x) x := by
    intro x
    exact (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable (T / 2) x)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt).const_add _
  have hzero : ∀ x ∈ Ioo 0 T, HasDerivAt (fun t => w t - v t) 0 x := by
    intro x hx
    have h := (hd x).fun_sub (hv x hx)
    rw [he (Ioo_subset_Icc_self hx), sub_self] at h
    exact h
  refine ⟨w, (continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)).continuousOn, ?_⟩
  intro x hx
  have hm : T / 2 ∈ Ioo 0 T := ⟨by linarith, by linarith⟩
  have hle := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun t => w t - v t) (C := 0)
    (fun t ht => (hzero t ht).differentiableAt)
    (fun t ht => by rw [(hzero t ht).deriv, norm_zero])
    (convex_Ioo 0 T) hm hx
  have hw : w (T / 2) = v (T / 2) := by simp [w]
  rw [hw, sub_self, sub_zero, zero_mul] at hle
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))

/-- No weighted bound on u is used to control the angular source. -/
theorem bounded_angular_source (hT : 0 < T) (hs : 1 ≤ s)
    {c u : ℤ → ℝ → ℂ} {M : ℝ} (hc : stripB T s c)
    (hu : ∀ n, ContinuousOn (u n) (Icc 0 T))
    (hM : ∀ n, ∀ x ∈ Icc 0 T, ‖u n x‖ ≤ M) :
    (∀ n, ContinuousOn (stripAngularProduct c u n) (Icc 0 T)) ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, ∀ x ∈ Icc 0 T, ‖stripAngularProduct c u n x‖ ≤ B := by
  obtain ⟨ha, sa, hb⟩ := stripB_majorant hT hs hc
  have hm := (norm_nonneg _).trans (hM 0 0 (left_mem_Icc.mpr hT.le))
  have hbound : ∀ n j, ∀ x ∈ Icc 0 T,
      ‖c j x * u (n - j) x‖ ≤ stripMajorant T c j * M := by
    intro n j x hx
    rw [norm_mul]
    exact mul_le_mul (hb j x hx) (hM _ x hx) (norm_nonneg _) (ha j)
  refine ⟨fun n => continuousOn_tsum (fun j => (hc.1 j).mul (hu (n - j)))
    (sa.mul_right M) (hbound n), ∑' j, stripMajorant T c j * M,
    tsum_nonneg (fun j => mul_nonneg (ha j) hm), ?_⟩
  intro n x hx
  have hjs := Summable.of_nonneg_of_le (fun j => norm_nonneg _)
    (fun j => hbound n j x hx) (sa.mul_right M)
  exact (norm_tsum_le_tsum_norm hjs).trans
    (hjs.tsum_le_tsum (fun j => hbound n j x hx) (sa.mul_right M))

theorem unweighted_green_le {T m x B : ℝ} (hT : 0 < T) (hm : 0 < m)
    (hx : x ∈ Icc 0 T) {f : ℝ → ℂ} (hf : ∀ y ∈ Icc 0 T, ‖f y‖ ≤ B) :
    ‖stripGreen T m f x‖ ≤ (T * B / 2) / m := by
  have hb : ∀ y ∈ Set.uIoc 0 T, ‖stripKernel T m x y • f y‖ ≤ (1 / (2 * m)) * B := by
    intro y hy
    rw [uIoc_of_le hT.le] at hy
    have hy' : y ∈ Icc 0 T := ⟨hy.1.le, hy.2⟩
    have he : Real.exp (-(m * |x - y|)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hm.le (abs_nonneg _)))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (stripKernel_nonneg hT hm hx hy')]
    exact mul_le_mul ((stripKernel_exp_le hT hm hx hy').trans
      (div_le_div_of_nonneg_right he (by positivity))) (hf y hy') (norm_nonneg _) (by positivity)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans_eq ?_
  rw [sub_zero, abs_of_pos hT]
  ring

private theorem sq_sum_pair {a b : ℤ → ℝ}
    (ha : Summable (fun n => a n ^ 2)) (hb : Summable (fun n => b n ^ 2)) :
    Summable (fun n => (a n + b n) ^ 2) :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun n => by nlinarith [sq_nonneg (a n - b n)]) ((ha.add hb).mul_left 2)

private theorem finite_low_bound (K : ℕ) (M : ℝ) :
    Summable (fun n : ℤ => (if K < n.natAbs then (0 : ℝ) else M) ^ 2) := by
  apply summable_of_ne_finset_zero (s := Finset.Icc (-(K : ℤ)) K)
  intro n hn
  have hnk : K < n.natAbs := by
    by_contra! hkn
    have hk : |n| ≤ (K : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hkn
    exact hn (Finset.mem_Icc.mpr (abs_le.mp hk))
  simp [hnk]

private theorem frequency_decay_bound (D : ℝ) :
    Summable (fun n : ℤ => (D / stripFreq n) ^ 2) := by
  have hs : Summable (fun n : ℤ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_int_pow.mpr (by norm_num)
  refine (hs.mul_left (D ^ 2)).congr ?_
  intro n
  rw [stripFreq_eq, div_pow, sq_abs, mul_one_div]

/-- A bounded physical coefficient family automatically has square-summable
uniform norms. The high modes gain 1/|n| directly from the real Green formula. -/
theorem bounded_to_uniformSq (hT : 0 < T) (hs : 1 ≤ s) (K q : ℕ)
    {c u du : ℤ → ℝ → ℂ} {M : ℝ} (hc : stripB T s c)
    (hu : ∀ n, ContinuousOn (u n) (Icc 0 T))
    (hM : ∀ n, ∀ x ∈ Icc 0 T, ‖u n x‖ ≤ M)
    (hz : Summable (fun n => (stripBracket n ^ q * ‖u n T‖) ^ 2))
    (h0 : ∀ n, u n 0 = 0)
    (hu' : ∀ n : ℤ, K < n.natAbs → ∀ x ∈ Ioo 0 T, HasDerivAt (u n) (du n x) x)
    (hdu : ∀ n : ℤ, K < n.natAbs → ∀ x ∈ Ioo 0 T,
      HasDerivAt (du n) (stripFreq n ^ 2 • u n x - stripAngularProduct c u n x) x) :
    stripUniformSq T u := by
  obtain ⟨hfc, B, hB, hfb⟩ := bounded_angular_source hT hs hc hu hM
  let D := T * B / 2
  have hD : 0 ≤ D := by unfold D; positivity
  let lo := fun n : ℤ => if K < n.natAbs then (0 : ℝ) else M
  let z := fun n => stripBracket n ^ q * ‖u n T‖
  let y := fun n => D / stripFreq n
  have hm := (norm_nonneg _).trans (hM 0 0 (left_mem_Icc.mpr hT.le))
  have hlo : ∀ n, 0 ≤ lo n := by
    intro n
    unfold lo
    split <;> positivity
  have hzy : ∀ n, 0 ≤ z n + y n := by
    intro n
    exact add_nonneg (mul_nonneg (pow_nonneg (stripBracket_nonneg n) _) (norm_nonneg _))
      (div_nonneg hD (by rw [stripFreq_eq]; exact abs_nonneg _))
  refine ⟨hu, fun n => lo n + (z n + y n), fun n => add_nonneg (hlo n) (hzy n),
    sq_sum_pair (finite_low_bound K M) (sq_sum_pair hz (frequency_decay_bound D)), ?_⟩
  intro n x hx
  by_cases hn : K < n.natAbs
  · have hp := strip_high_pos hn
    have he := strip_mode_eq_lift_add_Green hT hp (hfc n) (hu n) (h0 n) (hu' n hn) (hdu n hn) hx
    refine le_trans ?_ (le_add_of_nonneg_left (hlo n))
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add ?_ (unweighted_green_le hT hp hx (hfb n)))
    have h1 : 1 ≤ stripWeight T (stripFreq n) x := stripWeight_ge_one_of_nonneg hp.le hx
    exact ((le_mul_of_one_le_left (norm_nonneg _) h1).trans
      (stripLift_data_weighted_le hT hp hx (u n T))).trans
        (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (stripBracket_one_le n)))
  · have he : lo n = M := if_neg hn
    exact ((hM n x hx).trans_eq he.symm).trans (le_add_of_nonneg_right (hzy n))

/-- For a uniformly bounded physical family it is enough to know the
closed-interval continuity of each coefficient, the two boundary traces and
the mode equation in the open strip. Endpoint derivatives are recovered. -/
theorem bounded_strip_recovery (hT : 0 < T) (hs : 1 ≤ s) (a : ℝ) :
    ∃ (K : ℕ) (r : ℝ), 0 < r ∧
      ∀ {g : ℤ → ℂ} (hg : shapeData T (s + 1) g), shapeSize T (s + 1) g < r →
      ∀ {u du : ℤ → ℝ → ℂ} (hc : ∀ n, ContinuousOn (u n) (Icc 0 T))
      (hz : Summable (fun n => (stripBracket n ^ (s + 1) * ‖u n T‖) ^ 2)),
      (∃ M : ℝ, ∀ n, ∀ x ∈ Icc 0 T, ‖u n x‖ ≤ M) →
      (∀ n, u n 0 = 0) →
      (∀ n : ℤ, K < n.natAbs → ∀ x ∈ Ioo 0 T, HasDerivAt (u n) (du n x) x) →
      (∀ n : ℤ, K < n.natAbs → ∀ x ∈ Ioo 0 T,
        HasDerivAt (du n) (stripFreq n ^ 2 • u n x -
          stripAngularProduct (stripPotential a g) u n x) x) →
      stripB T (s + 1) u ∧
        ∀ n, EqOn (raw (s + 1) (shapeSolution hT hs K a (packShape hg)
          (packLow hT (s + 1) K hc) (packEnd (s + 1) (z := fun n => u n T) hz)) n)
          (u n) (Icc 0 T) := by
  obtain ⟨K, r, hr, hball⟩ := potential_neighborhood hT hs a
  refine ⟨K, r, hr, ?_⟩
  intro g hg hgsmall u du hc hz hbound h0 hu' hdu
  obtain ⟨M, hM⟩ := hbound
  have hu := bounded_to_uniformSq hT hs K (s + 1)
    (stripPotential_bound hT hs a hg).1 hc hM hz h0 hu' hdu
  have h := hball (packShape hg) (by rwa [packShape_norm])
  refine shapeSolution_recover hT hs K a (packShape hg) _ _ h hu
    (raw_packLow hT (s + 1) K hc) (endpoint_packEnd _ _) h0 hu' ?_
  rw [shapeCoeff_packShape]
  exact hdu

end StripPacked
end FPW

end
