import FPW.StripVolterra

/-!
# The mixed terminal and Dirichlet strip problem

For a fixed cutoff the low block is initialized by the outer traces.
The high block has zero inner trace and prescribed outer values. A
single bounded conjugation leaves the high block unchanged on the circular
base. Both blocks then have a jointly analytic Neumann inverse.
-/

noncomputable section
open Set Filter Topology MeasureTheory

namespace FPW
namespace StripPacked

variable {T : ℝ} {s : ℕ}

abbrev EndOp (T : ℝ) := StripPacked T →L[ℝ] StripPacked T

theorem raw_sub (q : ℕ) (U V : StripPacked T) (n : ℤ) (x : ℝ) :
    raw q (U - V) n x = raw q U n x - raw q V n x := by
  by_cases hx : x ∈ Icc 0 T
  · rw [raw_at _ _ _ hx, raw_at _ _ _ hx, raw_at _ _ _ hx]
    exact smul_sub _ _ _
  · simp [raw, hx]

def radialSquare (hT : 0 < T) (s K : ℕ) : EndOp T :=
  (squareOp hT s K).comp ((lowerOrder hT s).restrictScalars ℝ)

def bareProduct (hT : 0 < T) (hs : 1 ≤ s) (C : StripPacked T) : EndOp T :=
  (mulReal hT hs C).comp ((lowerOrder hT s).restrictScalars ℝ)

/-- Conjugate real potential multiplication on the entire Fourier family. -/
def tiltedProduct (hT : 0 < T) (hs : 1 ≤ s) (K : ℕ) (r : ℝ) :
    StripPacked T →L[ℝ] EndOp T :=
  let comp := ContinuousLinearMap.compL ℝ (StripPacked T) (StripPacked T) (StripPacked T)
  (comp (tiltOp hT s K r)).comp
    ((comp.flip (((lowerOrder hT s).restrictScalars ℝ).comp
      (tiltOp hT (s + 1) K (-r)))).comp (mulReal hT hs))

theorem tiltedProduct_apply (hT : 0 < T) (hs : 1 ≤ s) (K : ℕ) (r : ℝ)
    (C U : StripPacked T) :
    tiltedProduct hT hs K r C U = tiltOp hT s K r
      (bareProduct hT hs C (tiltOp hT (s + 1) K (-r) U)) := rfl

theorem raw_bareProduct (hT : 0 < T) (hs : 1 ≤ s) (C U : StripPacked T)
    (n : ℤ) {x : ℝ} (hx : x ∈ Icc 0 T) :
    raw s (bareProduct hT hs C U) n x =
      stripAngularProduct (raw s C) (raw (s + 1) U) n x := by
  change raw s (product hT hs C (lowerOrder hT s U)) n x = _
  rw [raw_product hT hs _ _ _ hx]
  simp only [raw_lowerOrder hT s U _ hx, stripAngularProduct]

theorem raw_bareProduct_zero (hT : 0 < T) (hs : 1 ≤ s) (a : ℝ)
    (U : StripPacked T) (n : ℤ) {x : ℝ} (hx : x ∈ Icc 0 T) :
    raw s (bareProduct hT hs (potential hT hs a 0) U) n x =
      (a ^ 2 * Real.exp (2 * x)) • raw (s + 1) U n x := by
  rw [raw_bareProduct hT hs _ _ _ hx, stripAngularProduct, tsum_eq_single 0]
  · simp [raw_potential_zero hT hs a _ hx, Complex.real_smul]
  · intro k hk
    simp [raw_potential_zero hT hs a _ hx, hk]

theorem tiltedProduct_zero (hT : 0 < T) (hs : 1 ≤ s) (K : ℕ) (r a : ℝ) :
    tiltedProduct hT hs K r (potential hT hs a 0) =
      bareProduct hT hs (potential hT hs a 0) := by
  apply ContinuousLinearMap.ext
  intro U
  apply raw_ext s
  intro n x hx
  rw [tiltedProduct_apply, raw_tiltOp _ _ _ _ _ _ hx, raw_bareProduct_zero _ _ _ _ _ hx,
    raw_bareProduct_zero _ _ _ _ _ hx, raw_tiltOp _ _ _ _ _ _ hx]
  rw [smul_comm (tilt ..) (a ^ 2 * Real.exp (2 * x)), smul_smul (tilt ..), tilt_cancel,
    one_smul]

/-- Combined high and low operator on the tilted unknown. The free Fourier
term n² appears with a plus sign in the low-mode Volterra formula. -/
def coupled (hT : 0 < T) (hs : 1 ≤ s) (K : ℕ) {α : ℝ} (hα : 0 < α)
    (C : StripPacked T) : EndOp T :=
  let D := tiltedProduct hT hs K (K + α) C
  ((green hT s K).restrictScalars ℝ).comp D +
    ((volterra hT s K hα).restrictScalars ℝ).comp (radialSquare hT s K - D)

theorem coupled_apply (hT : 0 < T) (hs : 1 ≤ s) (K : ℕ) {α : ℝ} (hα : 0 < α)
    (C U : StripPacked T) :
    coupled hT hs K hα C U =
      green hT s K (tiltedProduct hT hs K (K + α) C U) +
      volterra hT s K hα (radialSquare hT s K U - tiltedProduct hT hs K (K + α) C U) := rfl

/-- At the circular base, the high block is exactly the previous Green
operator. The low generator is independent of the tilt parameter. -/
theorem coupled_base_eq (hT : 0 < T) (hs : 1 ≤ s) (K : ℕ) {α : ℝ} (hα : 0 < α)
    (a : ℝ) :
    coupled hT hs K hα (potential hT hs a 0) =
      highOperator hT hs K (potential hT hs a 0) +
      ((volterra hT s K hα).restrictScalars ℝ).comp
        (radialSquare hT s K - bareProduct hT hs (potential hT hs a 0)) := by
  unfold coupled
  rw [tiltedProduct_zero]
  rfl

theorem coupled_base_small (hT : 0 < T) (hs : 1 ≤ s) (K : ℕ)
    (a : ℝ) (h : Admissible hT hs K (potential hT hs a 0)) :
    ∃ (α : ℝ) (hα : 0 < α), ‖coupled hT hs K hα (potential hT hs a 0)‖ < 3 / 4 := by
  let B := radialSquare hT s K - bareProduct hT hs (potential hT hs a 0)
  let α := 4 * ((K : ℝ) + 1) * T * ‖B‖ + 1
  have hα : 0 < α := by unfold α; positivity
  refine ⟨α, hα, ?_⟩
  let V := (volterra hT s K hα).restrictScalars ℝ
  have hv : ‖V‖ ≤ ((K : ℝ) + 1) * (T / α) := volterra_norm hT s K hα
  have hlow : ‖V.comp B‖ < 1 / 4 := by
    refine ((V.opNorm_comp_le B).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _))).trans_lt ?_
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_lt_iff₀ hα]
    unfold α
    linarith
  rw [coupled_base_eq]
  exact (norm_add_le (highOperator hT hs K (potential hT hs a 0)) (V.comp B)).trans_lt
    ((add_lt_add h.small hlow).trans_eq (show (1 : ℝ) / 2 + 1 / 4 = 3 / 4 by norm_num))

private theorem op_analyticAt {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P}
    {f : P → EndOp T} (hf : AnalyticAt ℝ f p) (L : EndOp T) :
    AnalyticAt ℝ (fun q => L.comp (f q)) p := by
  let comp := ContinuousLinearMap.compL ℝ (StripPacked T) (StripPacked T) (StripPacked T)
  have hL : AnalyticAt ℝ (fun B : EndOp T => L.comp B) (f p) := by
    exact ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := EndOp T) (F := EndOp T) (comp L) (f p)
  exact hL.comp hf

theorem coupled_analyticAt {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P}
    (hT : 0 < T) (hs : 1 ≤ s) (K : ℕ) {α : ℝ} (hα : 0 < α)
    {C : P → StripPacked T} (hC : AnalyticAt ℝ C p) :
    AnalyticAt ℝ (fun q => coupled hT hs K hα (C q)) p := by
  have hD : AnalyticAt ℝ (fun X => tiltedProduct hT hs K (K + α) X) (C p) := by
    exact ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := StripPacked T)
      (F := EndOp T) (tiltedProduct hT hs K (K + α)) (C p)
  have hd := hD.comp hC
  exact (op_analyticAt hd ((green hT s K).restrictScalars ℝ)).fun_add
    (op_analyticAt ((analyticAt_const (v := radialSquare hT s K)).fun_sub hd)
      ((volterra hT s K hα).restrictScalars ℝ))

/-- Both the auxiliary high-mode and the full mixed inverse are controlled
in a common puncture-free neighborhood of the circle. -/
structure MixedAdmissible (hT : 0 < T) (hs : 1 ≤ s) (K : ℕ)
    {α : ℝ} (hα : 0 < α) (a : ℝ) (g : StripEndpoint) : Prop where
  high : Admissible hT hs K (potential hT hs a g)
  bound : ‖coupled hT hs K hα (potential hT hs a g)‖ < 1

theorem cauchy_neighborhood (hT : 0 < T) (hs : 1 ≤ s) (a : ℝ) :
    ∃ (K : ℕ) (α : ℝ) (hα : 0 < α) (r : ℝ), 0 < r ∧ ∀ g : StripEndpoint, ‖g‖ < r →
      MixedAdmissible hT hs K hα a g := by
  obtain ⟨K, r, hr, ha⟩ := potential_neighborhood hT hs a
  obtain ⟨α, hα, hbase⟩ := coupled_base_small hT hs K a
    (ha 0 (by simpa only [norm_zero] using hr))
  have hc := (coupled_analyticAt hT hs K hα (potential_analyticAt hT hs a 0)).continuousAt
  have hsml : ∀ᶠ g in 𝓝 (0 : StripEndpoint), ‖coupled hT hs K hα (potential hT hs a g)‖ < 1 :=
    (ContinuousAt.norm (E := EndOp T) hc).eventually_lt (g := fun _ => (1 : ℝ))
      continuousAt_const (hbase.trans (by norm_num))
  obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff.mp hsml
  refine ⟨K, α, hα, min r δ, lt_min hr hδ, ?_⟩
  intro g hg
  exact ⟨ha g (lt_min_iff.mp hg).1, hsmall (by rw [dist_zero_right]; exact (lt_min_iff.mp hg).2)⟩

/-- Full terminal values, and only the low terminal radial derivatives. -/
def cauchyData (hT : 0 < T) (q K : ℕ) (r : ℝ) (z d : StripEndpoint) : StripPacked T :=
  liftOuter hT q K z + tiltOp hT q K r (datumValue hT q K z + datumSlope hT q K d)

def tiltedSolution (hT : 0 < T) (hs : 1 ≤ s) (K : ℕ) {α : ℝ} (hα : 0 < α)
    (a : ℝ) (g z d : StripEndpoint) : StripPacked T :=
  Ring.inverse (1 - coupled hT hs K hα (potential hT hs a g))
    (cauchyData hT (s + 1) K (K + α) z d)

/-- Reconstruction from the moving shape and outer Cauchy data alone. -/
def cauchySolution (hT : 0 < T) (hs : 1 ≤ s) (K : ℕ) {α : ℝ} (hα : 0 < α)
    (a : ℝ) (g z d : StripEndpoint) : StripPacked T :=
  tiltOp hT (s + 1) K (-(K + α)) (tiltedSolution hT hs K hα a g z d)

theorem tiltedSolution_series (hT : 0 < T) (hs : 1 ≤ s) (K : ℕ) {α : ℝ} (hα : 0 < α)
    (a : ℝ) (g z d : StripEndpoint) (h : MixedAdmissible hT hs K hα a g) :
    HasSum (fun j : ℕ => (coupled hT hs K hα (potential hT hs a g) ^ j)
      (cauchyData hT (s + 1) K (K + α) z d)) (tiltedSolution hT hs K hα a g z d) :=
  (ContinuousLinearMap.apply ℝ (StripPacked T) (cauchyData hT (s + 1) K (K + α) z d)).hasSum
    (hasSum_geom_series_inverse _ h.bound)

theorem tiltedSolution_iff (hT : 0 < T) (hs : 1 ≤ s) (K : ℕ) {α : ℝ} (hα : 0 < α)
    (a : ℝ) (g z d : StripEndpoint) (h : MixedAdmissible hT hs K hα a g)
    (W : StripPacked T) :
    W = tiltedSolution hT hs K hα a g z d ↔
      W = cauchyData hT (s + 1) K (K + α) z d + coupled hT hs K hα (potential hT hs a g) W := by
  let A := coupled hT hs K hα (potential hT hs a g)
  let b := cauchyData hT (s + 1) K (K + α) z d
  have hU := isUnit_one_sub_of_norm_lt_one (x := A) h.bound
  constructor
  · intro hw
    subst W
    have he := DFunLike.congr_fun (Ring.mul_inverse_cancel (1 - A) hU) b
    rw [mul_apply_eq_comp, sub_apply, one_apply_eq_self, one_apply_eq_self,
      sub_eq_iff_eq_add] at he
    exact he
  · intro hw
    have he : (1 - A) W = b := by
      rw [sub_apply, one_apply_eq_self, sub_eq_iff_eq_add]
      exact hw
    have hh := DFunLike.congr_fun (Ring.inverse_mul_cancel (1 - A) hU) W
    rw [mul_apply_eq_comp, he, one_apply_eq_self] at hh
    exact hh.symm

section Analytic

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P}

theorem cauchyData_analyticAt (hT : 0 < T) (q K : ℕ) (r : ℝ) {z d : P → StripEndpoint}
    (hz : AnalyticAt ℝ z p) (hd : AnalyticAt ℝ d p) :
    AnalyticAt ℝ (fun t => cauchyData hT q K r (z t) (d t)) p := by
  have hhi := (((liftOuter hT q K).restrictScalars ℝ).analyticAt _).comp hz
  have hv := ((datumValue hT q K).analyticAt _).comp hz
  have hslope := ((datumSlope hT q K).analyticAt _).comp hd
  exact hhi.fun_add (((tiltOp hT q K r).analyticAt _).comp (hv.fun_add hslope))

theorem cauchySolution_analyticAt (hT : 0 < T) (hs : 1 ≤ s) (K : ℕ) {α : ℝ} (hα : 0 < α)
    (a : ℝ) {g z d : P → StripEndpoint} (hg : AnalyticAt ℝ g p) (hz : AnalyticAt ℝ z p)
    (hd : AnalyticAt ℝ d p) (h : MixedAdmissible hT hs K hα a (g p)) :
    AnalyticAt ℝ (fun t => cauchySolution hT hs K hα a (g t) (z t) (d t)) p := by
  let A := fun t => coupled hT hs K hα (potential hT hs a (g t))
  have hA : AnalyticAt ℝ A p := coupled_analyticAt hT hs K hα
    ((potential_analyticAt hT hs a _).comp hg)
  have hI : AnalyticAt ℝ Ring.inverse (1 - A p) := by
    exact analyticAt_inverse (𝕜 := ℝ) (A := EndOp T) (Units.oneSub (A p) h.bound)
  have hsub : AnalyticAt ℝ (fun t => 1 - A t) p :=
    (analyticAt_const (v := (1 : EndOp T))).fun_sub hA
  have hIA : AnalyticAt ℝ (fun t => Ring.inverse (1 - A t)) p :=
    AnalyticAt.comp (f := fun t => 1 - A t) hI hsub
  have hB := cauchyData_analyticAt hT (s + 1) K (K + α) hz hd
  have hsol : AnalyticAt ℝ (fun t => tiltedSolution hT hs K hα a (g t) (z t) (d t)) p :=
    ((ContinuousLinearMap.apply ℝ (StripPacked T)).analyticAt_bilinear _).comp₂ hB hIA
  exact ((tiltOp hT (s + 1) K (-(K + α))).analyticAt _).comp hsol

end Analytic

/-! ### Decoding the two blocks -/

theorem raw_cauchyData_high (hT : 0 < T) (q K : ℕ) (r : ℝ) (z d : StripEndpoint)
    {n : ℤ} (hn : K < n.natAbs) {x : ℝ} (hx : x ∈ Icc 0 T) :
    raw q (cauchyData hT q K r z d) n x = stripLift T (stripFreq n) x • endpoint q z n := by
  rw [cauchyData, raw_add, raw_liftOuter _ _ _ _ _ hx, raw_tiltOp _ _ _ _ _ _ hx,
    raw_add, raw_datumValue _ _ _ _ _ hx, raw_datumSlope _ _ _ _ _ hx]
  simp [stripHighLift, hn]

theorem raw_cauchyData_low (hT : 0 < T) (q K : ℕ) (r : ℝ) (z d : StripEndpoint)
    {n : ℤ} (hn : n.natAbs ≤ K) {x : ℝ} (hx : x ∈ Icc 0 T) :
    raw q (cauchyData hT q K r z d) n x =
      tilt T K r n x • (endpoint q z n + (x - T) • endpoint q d n) := by
  rw [cauchyData, raw_add, raw_liftOuter _ _ _ _ _ hx, raw_tiltOp _ _ _ _ _ _ hx,
    raw_add, raw_datumValue _ _ _ _ _ hx, raw_datumSlope _ _ _ _ _ hx]
  simp [stripHighLift, not_lt.mpr hn]

theorem raw_coupled_high (hT : 0 < T) (hs : 1 ≤ s) (K : ℕ) {α : ℝ} (hα : 0 < α)
    (C U : StripPacked T) {n : ℤ} (hn : K < n.natAbs) {x : ℝ} (hx : x ∈ Icc 0 T) :
    raw (s + 1) (coupled hT hs K hα C U) n x =
      stripGreen T (stripFreq n) (raw s (tiltedProduct hT hs K (K + α) C U) n) x := by
  rw [coupled_apply, raw_add, raw_green _ _ _ _ _ hx, raw_volterra _ _ _ _ _ _ hx]
  simp [stripHighGreen, lowIntegral, hn]

theorem raw_coupled_low (hT : 0 < T) (hs : 1 ≤ s) (K : ℕ) {α : ℝ} (hα : 0 < α)
    (C U : StripPacked T) {n : ℤ} (hn : n.natAbs ≤ K) {x : ℝ} (hx : x ∈ Icc 0 T) :
    raw (s + 1) (coupled hT hs K hα C U) n x = vMode T (K + α)
      (raw s (radialSquare hT s K U - tiltedProduct hT hs K (K + α) C U) n) x := by
  rw [coupled_apply, raw_add, raw_green _ _ _ _ _ hx, raw_volterra _ _ _ _ _ _ hx]
  simp [stripHighGreen, lowIntegral, not_lt.mpr hn]

theorem raw_tiltedProduct (hT : 0 < T) (hs : 1 ≤ s) (K : ℕ) (r : ℝ)
    (C U : StripPacked T) (n : ℤ) {x : ℝ} (hx : x ∈ Icc 0 T) :
    raw s (tiltedProduct hT hs K r C (tiltOp hT (s + 1) K r U)) n x =
      tilt T K r n x • stripAngularProduct (raw s C) (raw (s + 1) U) n x := by
  rw [tiltedProduct_apply, tiltOp_reverse, raw_tiltOp _ _ _ _ _ _ hx,
    raw_bareProduct hT hs _ _ _ hx]

theorem raw_radialSquare_low (hT : 0 < T) (s K : ℕ) (r : ℝ) (U : StripPacked T)
    {n : ℤ} (hn : n.natAbs ≤ K) {x : ℝ} (hx : x ∈ Icc 0 T) :
    raw s (radialSquare hT s K (tiltOp hT (s + 1) K r U)) n x =
      tilt T K r n x • (stripFreq n ^ 2 • raw (s + 1) U n x) := by
  change raw s (squareOp hT s K (lowerOrder hT s (tiltOp hT (s + 1) K r U))) n x = _
  rw [raw_squareOp _ _ _ _ _ hx, raw_lowerOrder _ _ _ _ hx,
    raw_tiltOp _ _ _ _ _ _ hx, capSquare, if_neg (not_lt.mpr hn), smul_comm]

private theorem vMode_remove_tilt {r x : ℝ} {f g : ℝ → ℂ}
    (he : ∀ y ∈ Icc 0 T, g y = Real.exp (r * (y - T)) • f y)
    (hx : x ∈ Icc 0 T) :
    vMode T r g x = Real.exp (r * (x - T)) • volterraMode T f x := by
  rw [vMode_factor]
  apply congrArg (fun z : ℂ => Real.exp (r * (x - T)) • z)
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le hx.2] at hy
  have hy' : y ∈ Icc 0 T := ⟨hx.1.trans hy.1, hy.2⟩
  simp only [he y hy', neg_mul, Real.exp_neg, inv_smul_smul₀ (Real.exp_pos _).ne']

private theorem stripGreen_congr (hT : 0 < T) (m x : ℝ) {f g : ℝ → ℂ}
    (he : EqOn f g (Icc 0 T)) : stripGreen T m f x = stripGreen T m g x := by
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le hT.le] at hy
  simp only [he hy]

/-- Reconstruction from a weighted solution, using the terminal Cauchy
data only in the low block and the two values in the high block. -/
theorem cauchySolution_of_weighted (hT : 0 < T) (hs : 1 ≤ s) (K : ℕ)
    {α : ℝ} (hα : 0 < α) (a : ℝ) (g z d : StripEndpoint)
    (h : MixedAdmissible hT hs K hα a g)
    {u du : ℤ → ℝ → ℂ} (hu : stripB T (s + 1) u)
    (hz : endpoint (s + 1) z = fun j => u j T)
    (hd : ∀ j : ℤ, j.natAbs ≤ K → endpoint (s + 1) d j = du j T)
    (hv : ∀ j : ℤ, j.natAbs ≤ K → ContinuousOn (du j) (Ioc 0 T))
    (h0 : ∀ n, u n 0 = 0)
    (hu' : ∀ n, ∀ x ∈ Ioo 0 T, HasDerivAt (u n) (du n x) x)
    (hdu : ∀ n, ∀ x ∈ Ioo 0 T, HasDerivAt (du n) (stripFreq n ^ 2 • u n x -
      stripAngularProduct (raw s (potential hT hs a g)) u n x) x) :
    cauchySolution hT hs K hα a g z d = pack hT hu := by
  let C := potential hT hs a g
  let F := stripAngularProduct (raw s C) u
  let U := pack hT hu
  let W := tiltOp hT (s + 1) K (K + α) U
  let D := tiltedProduct hT hs K (K + α) C W
  obtain ⟨ha, sa, hb⟩ := stripB_majorant hT hs (raw_mem hT s C)
  have hFc : ∀ n, ContinuousOn (F n) (Icc 0 T) :=
    (stripAngularProduct_pointmass (raw_mem hT s C).1 ha sa hb (stripB_uniformSq hT hu)).1.1
  have hw : ∀ n, ∀ y ∈ Icc 0 T, raw (s + 1) W n y = tilt T K (K + α) n y • u n y := by
    intro n y hy
    unfold W U
    rw [raw_tiltOp _ _ _ _ _ _ hy, raw_pack hT hu _ hy]
  have hD : ∀ n, ∀ y ∈ Icc 0 T, raw s D n y = tilt T K (K + α) n y • F n y := by
    intro n y hy
    unfold D W U
    rw [raw_tiltedProduct _ _ _ _ _ _ _ hy]
    simp only [stripAngularProduct, F, raw_pack hT hu _ hy]
  have he : W = cauchyData hT (s + 1) K (K + α) z d + coupled hT hs K hα C W := by
    apply raw_ext (s + 1)
    intro n x hx
    rw [hw n x hx, raw_add]
    by_cases hn : K < n.natAbs
    · rw [raw_cauchyData_high _ _ _ _ _ _ hn hx, raw_coupled_high _ _ _ _ _ _ hn hx,
        hz, tilt, if_pos hn, one_smul]
      have hgreen : stripGreen T (stripFreq n) (raw s D n) x =
          stripGreen T (stripFreq n) (F n) x := by
        apply stripGreen_congr hT
        intro y hy
        rw [hD n y hy, tilt, if_pos hn, one_smul]
      rw [hgreen]
      exact strip_mode_eq_lift_add_Green hT (strip_high_pos hn) (hFc n) (hu.1 n) (h0 n)
        (hu' n) (hdu n) hx
    · have hn' := le_of_not_gt hn
      let f := fun y => stripFreq n ^ 2 • u n y - F n y
      have hf : ContinuousOn f (Icc 0 T) :=
        (continuousOn_const.smul (hu.1 n)).sub (hFc n)
      have hvol := volterraMode_terminal hT (hu.1 n) (hv n hn') hf (hu' n) (hdu n) hx
      have hlo : ∀ y ∈ Icc 0 T, raw s (radialSquare hT s K W - D) n y =
          Real.exp ((K + α) * (y - T)) • f y := by
        intro y hy
        rw [raw_sub, hD n y hy]
        unfold W U
        rw [raw_radialSquare_low _ _ _ _ _ hn' hy, raw_pack _ _ _ hy, ← smul_sub, tilt, if_neg hn]
      rw [raw_cauchyData_low _ _ _ _ _ _ hn' hx, raw_coupled_low _ _ _ _ _ _ hn' hx,
        hz, hd n hn', vMode_remove_tilt hlo hx, tilt, if_neg hn, ← smul_add]
      exact congrArg (fun w : ℂ => Real.exp ((K + α) * (x - T)) • w) hvol
  have hit := (tiltedSolution_iff hT hs K hα a g z d h W).mpr he
  rw [cauchySolution, ← hit]
  exact tiltOp_reverse hT _ _ _ U

/-- A bounded real-strip solution is recovered by the analytic mixed inverse.
The low modes enter only by their terminal values and slopes. There is no
assumption on the dependence of the physical solution on the shape. -/
theorem cauchySolution_recover (hT : 0 < T) (hs : 1 ≤ s) (K : ℕ)
    {α : ℝ} (hα : 0 < α) (a : ℝ) (g z d : StripEndpoint)
    (h : MixedAdmissible hT hs K hα a g)
    {u du : ℤ → ℝ → ℂ} {M : ℝ}
    (hu : ∀ n, ContinuousOn (u n) (Icc 0 T))
    (hM : ∀ n, ∀ x ∈ Icc 0 T, ‖u n x‖ ≤ M)
    (hz : endpoint (s + 1) z = fun j => u j T)
    (hd : ∀ j : ℤ, j.natAbs ≤ K → endpoint (s + 1) d j = du j T)
    (hv : ∀ j : ℤ, j.natAbs ≤ K → ContinuousOn (du j) (Ioc 0 T))
    (h0 : ∀ n, u n 0 = 0)
    (hu' : ∀ n, ∀ x ∈ Ioo 0 T, HasDerivAt (u n) (du n x) x)
    (hdu : ∀ n, ∀ x ∈ Ioo 0 T, HasDerivAt (du n) (stripFreq n ^ 2 • u n x -
      stripAngularProduct (stripPotential a (shapeCoeff T (s + 1) g)) u n x) x) :
    stripB T (s + 1) u ∧
      ∀ n, EqOn (raw (s + 1) (cauchySolution hT hs K hα a g z d) n) (u n) (Icc 0 T) := by
  have hz' := endpoint_summable (s + 1) z
  rw [hz] at hz'
  let C := potential hT hs a g
  have hdu' : ∀ n, ∀ x ∈ Ioo 0 T, HasDerivAt (du n) (stripFreq n ^ 2 • u n x -
      stripAngularProduct (raw s C) u n x) x := by
    intro n x hx
    unfold stripAngularProduct C
    simp only [raw_potential hT hs a g _ (Ioo_subset_Icc_self hx)]
    exact hdu n x hx
  have hup := bounded_to_uniformSq hT hs K (s + 1) (raw_mem hT s C) hu hM hz' h0
    (fun n _ => hu' n) (fun n _ => hdu' n)
  have hmem := (solution_recover hT hs K C (packLow hT (s + 1) K hu) z h.high hup
    (raw_packLow hT (s + 1) K hu) hz h0 (fun n _ => hu' n) (fun n _ => hdu' n)).1
  refine ⟨hmem, ?_⟩
  rw [cauchySolution_of_weighted hT hs K hα a g z d h hmem hz hd hv h0 hu' hdu']
  exact fun n _ hx => raw_pack hT hmem n hx

set_option maxHeartbeats 550000 in
/-- A single choice of cutoff and tilt works on an open shape ball,
with arbitrary terminal data. -/
theorem cauchySolution_joint (hT : 0 < T) (hs : 1 ≤ s) (a : ℝ) :
    ∃ (K : ℕ) (α : ℝ) (hα : 0 < α) (r : ℝ), 0 < r ∧
      (∀ g : StripEndpoint, ‖g‖ < r → MixedAdmissible hT hs K hα a g) ∧
      AnalyticOnNhd ℝ (fun p : StripEndpoint × StripEndpoint × StripEndpoint =>
        cauchySolution hT hs K hα a p.1 p.2.1 p.2.2) {p | ‖p.1‖ < r} := by
  obtain ⟨K, α, hα, r, hr, hball⟩ := cauchy_neighborhood hT hs a
  refine ⟨K, α, hα, r, hr, hball, ?_⟩
  intro p hp
  have htail := (ContinuousLinearMap.snd ℝ StripEndpoint (StripEndpoint × StripEndpoint)).analyticAt p
  have hfirst := (ContinuousLinearMap.fst ℝ StripEndpoint (StripEndpoint × StripEndpoint)).analyticAt p
  have hsecond := ((ContinuousLinearMap.fst ℝ StripEndpoint StripEndpoint).analyticAt p.2).comp htail
  have hthird := ((ContinuousLinearMap.snd ℝ StripEndpoint StripEndpoint).analyticAt p.2).comp htail
  exact cauchySolution_analyticAt hT hs K hα a hfirst hsecond hthird (hball p.1 hp)

end StripPacked
end FPW

end
