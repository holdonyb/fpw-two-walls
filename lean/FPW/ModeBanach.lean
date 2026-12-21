import FPW.ModeBlock
import FPW.ImplicitWall
import FPW.Nicholson
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.PSeries
import FPW.BesselZeros


/-!
# The projected wall derivative as a Banach space isomorphism

We put the exponential factors and the common Sobolev weight into the two
entries of each positive/negative Fourier pair. In these coordinates both
Banach spaces are a real mean times the same complete ℓ² space. The
coordinate observations below undo both scalings. Thus checking (5) uses
the original coefficients, even when only directional derivatives of
individual coefficients have been computed.
-/

noncomputable section

open Filter Topology Set
open scoped lp NNReal ENNReal

namespace FPW.ModeBanach

open ModeBlock

/-- n indexes the pair ±(n+1). -/
abbrev Tail := ℓ²(ℕ, Pair)

/-- The real zero mode and the fully weighted nonzero pairs. -/
abbrev Space := ℝ × Tail

theorem complete : CompleteSpace Space := inferInstance

theorem tail_norm_sq (x : Tail) : ‖x‖^2 = ∑' n, ‖x n‖^2 := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by simp
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.norm_rpow_eq_tsum hp x

theorem tail_iff {f : ℕ → Pair} :
    Memℓp f 2 ↔ Summable (fun n => ‖f n‖^2) := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by simp
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (memℓp_gen_iff hp (f := f))

/-- Absorb a positive Sobolev weight. It may grow arbitrarily fast. -/
def absorb {w : ℕ → ℝ} (hw : ∀ n, 0 < w n) : coeffSubmodule w ≃ₗ[ℝ] Tail where
  toFun x := ⟨fun n => w n • x.1 n, by
    apply tail_iff.mpr
    have hx : Weighted w x.1 := x.2
    simpa only [Weighted, norm_smul, Real.norm_of_nonneg (hw _).le] using hx⟩
  invFun y := ⟨fun n => (w n)⁻¹ • y n, by
    change Weighted w _
    unfold Weighted
    have heq (n : ℕ) : w n * ‖(w n)⁻¹ • y n‖ = ‖y n‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr (hw n)).le, ← mul_assoc,
        mul_inv_cancel₀ (hw n).ne', one_mul]
    simp only [heq]
    exact tail_iff.mp (lp.memℓp y)⟩
  left_inv x := by
    apply Subtype.ext
    funext n
    exact inv_smul_smul₀ (hw n).ne' (x.1 n)
  right_inv y := by
    apply lp.ext
    funext n
    exact smul_inv_smul₀ (hw n).ne' (y n)
  map_add' x y := lp.ext (funext (fun n => smul_add (w n) (x.1 n) (y.1 n)))
  map_smul' r x := lp.ext (funext (fun n => smul_comm (w n) r (x.1 n)))

theorem absorb_norm_sq {w : ℕ → ℝ} (hw : ∀ n, 0 < w n) (x : coeffSubmodule w) :
    ‖absorb hw x‖^2 = ∑' n, (w n * ‖x.1 n‖)^2 := by
  rw [tail_norm_sq]
  apply tsum_congr
  intro n
  change ‖w n • x.1 n‖^2 = _
  rw [norm_smul, Real.norm_of_nonneg (hw _).le]

/-! ## Diagonal operators on the completed sequence space -/

private theorem block_bound {D : ℕ → Pair →L[ℂ] Pair} {K : ℝ}
    (hK : 0 < K) (hD : ∀ n, ‖D n‖ ≤ K) (x : Tail) (n : ℕ) :
    ‖D n (x n)‖ ≤ ‖(K • x : Tail) n‖ := by
  change ‖D n (x n)‖ ≤ ‖K • x n‖
  rw [norm_smul, Real.norm_of_nonneg hK.le]
  exact ((D n).le_opNorm (x n)).trans (mul_le_mul_of_nonneg_right (hD n) (norm_nonneg _))

def diagonal (D : ℕ → Pair →L[ℂ] Pair) (hu : ∃ K : ℝ, 0 < K ∧ ∀ n, ‖D n‖ ≤ K) :
    Tail →L[ℂ] Tail := by
  let A : Tail →ₗ[ℂ] Tail :=
    { toFun := fun x => ⟨fun n => D n (x n), by
        obtain ⟨K,hK,hD⟩ := hu
        exact (lp.memℓp (K • x)).mono' (block_bound hK hD x)⟩
      map_add' := fun x y => lp.ext (funext (fun n => (D n).map_add (x n) (y n)))
      map_smul' := fun c x => lp.ext (funext (fun n => (D n).map_smul c (x n))) }
  apply A.mkContinuousOfExistsBound
  obtain ⟨K,hK,hD⟩ := hu
  refine ⟨K, fun x => ?_⟩
  calc
    ‖A x‖ ≤ ‖K • x‖ := lp.norm_mono (by simp) (block_bound hK hD x)
    _ = _ := by rw [norm_smul, Real.norm_of_nonneg hK.le]

theorem diagonal_apply (D : ℕ → Pair →L[ℂ] Pair)
    (hu : ∃ K : ℝ, 0 < K ∧ ∀ n, ‖D n‖ ≤ K) (x : Tail) (n : ℕ) :
    diagonal D hu x n = D n (x n) := rfl

/-- No additional operator invertibility assumption is needed for the tail. -/
def onTail {E : ℕ → Pair ≃L[ℂ] Pair} (hu : Uniform E) : Tail ≃L[ℂ] Tail := by
  let A := diagonal (fun n => (E n).toContinuousLinearMap) (by
    obtain ⟨K,hK,h⟩ := hu
    exact ⟨K,hK,fun n => (h n).1⟩)
  let B := diagonal (fun n => (E n).symm.toContinuousLinearMap) (by
    obtain ⟨K,hK,h⟩ := hu
    exact ⟨K,hK,fun n => (h n).2⟩)
  exact
    { toLinearEquiv :=
        { A.toLinearMap with
          invFun := B
          left_inv := fun x => lp.ext (funext fun n => (E n).symm_apply_apply (x n))
          right_inv := fun x => lp.ext (funext fun n => (E n).apply_symm_apply (x n)) }
      continuous_toFun := A.continuous
      continuous_invFun := B.continuous }

theorem onTail_apply {E : ℕ → Pair ≃L[ℂ] Pair} (hu : Uniform E) (x : Tail) (n : ℕ) :
    onTail hu x n = E n (x n) := rfl

theorem onTail_symm_apply {E : ℕ → Pair ≃L[ℂ] Pair} (hu : Uniform E) (x : Tail) (n : ℕ) :
    (onTail hu).symm x n = (E n).symm (x n) := rfl


/-! ## Real mean together with all pairs -/

section
variable {L b C : ℝ} {R : ℕ → ℂ}

/-- The transfer data needed to turn (5) into an isomorphism. -/
structure Transfer (L b C : ℝ) (R : ℕ → ℂ) : Prop where
  gap : 0 < L
  radius : 0 < b
  strict : StrictRatios R
  asymptotic : ScaledLimit L R
  first : R 1 = ((C / b : ℝ) : ℂ)
  small : ‖R 1‖ < 1

/-- Continuous real linear equivalence on the actual complete spaces. -/
def shape (h : Transfer L b C R) : Space ≃L[ℝ] Space :=
  (mean h.radius h.first h.small).prodCongr
    ((onTail (paired_uniform h.gap h.radius.ne' (C_ne_zero h.strict h.first)
      h.strict h.asymptotic)).restrictScalars ℝ)

theorem shape_mean (h : Transfer L b C R) (x : Space) :
    ((shape h x).1 : ℂ) = meanRaw b C R x.1 :=
  (mean_formulaFive h.radius h.first h.small x.1).symm

theorem shape_pair (h : Transfer L b C R) (x : Space) (n : ℕ) :
    (shape h x).2 n =
      paired h.gap h.radius.ne' (C_ne_zero h.strict h.first) h.strict n (x.2 n) := rfl

/-- The Banach map intertwines the weighted sequence map of ModeBlock. -/
theorem shape_absorb (h : Transfer L b C R) {w : ℕ → ℝ} (hw : ∀ n, 0 < w n)
    (x : ℝ × coeffSubmodule w) :
    shape h (x.1, absorb hw x.2) =
      let y := projectedLinear h.gap h.radius h.strict h.asymptotic h.first h.small w x
      (y.1, absorb hw y.2) := by
  apply Prod.ext
  · rfl
  · apply lp.ext
    funext n
    exact ((paired h.gap h.radius.ne' (C_ne_zero h.strict h.first) h.strict n).restrictScalars ℝ
      ).map_smul (w n) (x.2.1 n)

/-- Observing Fourier coefficients removes the Sobolev weight. -/
def observe (w : ℕ → ℝ) (n : ℕ) : Space →L[ℝ] Pair :=
  (w n)⁻¹ • ((lp.evalCLM ℝ (fun _ : ℕ => Pair) 2 n).comp
    (ContinuousLinearMap.snd ℝ ℝ Tail))

def input (L : ℝ) (w : ℕ → ℝ) (n : ℕ) : Space →L[ℝ] Pair :=
  (inputChart (scale_pos L (n+1)).ne').symm.toContinuousLinearMap.comp (observe w n)

def output (L : ℝ) (w : ℕ → ℝ) (n : ℕ) : Space →L[ℝ] Pair :=
  (outputChart (scale_pos L (n+1)).ne').symm.toContinuousLinearMap.comp (observe w n)

theorem input_apply (L : ℝ) (w : ℕ → ℝ) (n : ℕ) (x : Space) :
    input L w n x = (inputChart (scale_pos L (n+1)).ne').symm
      ((w n)⁻¹ • x.2 n) := rfl

theorem output_apply (L : ℝ) (w : ℕ → ℝ) (n : ℕ) (x : Space) :
    output L w n x = (outputChart (scale_pos L (n+1)).ne').symm
      ((w n)⁻¹ • x.2 n) := rfl

theorem output_ext (L : ℝ) {w : ℕ → ℝ} (hw : ∀ n, 0 < w n) {x y : Space}
    (hm : x.1 = y.1) (ht : ∀ n, output L w n x = output L w n y) : x = y := by
  refine Prod.ext hm (lp.ext (funext fun n => ?_))
  have he := ht n
  rw [output_apply, output_apply] at he
  exact smul_right_injective Pair (inv_ne_zero (hw n).ne')
    ((outputChart (scale_pos L (n+1)).ne').symm.injective he)

/-- Acting on unscaled, unconjugated data gives precisely the raw formula. -/
theorem shape_output (h : Transfer L b C R) (w : ℕ → ℝ) (x : Space) (n : ℕ) :
    output L w n (shape h x) =
      formulaFive b C R n (displacements (scale L (n+1)) (input L w n x)) := by
  let E := paired h.gap h.radius.ne' (C_ne_zero h.strict h.first) h.strict n
  rw [← rawEquiv_apply h.gap h.radius.ne' (C_ne_zero h.strict h.first) h.strict,
    output_apply, shape_pair, input_apply]
  change (outputChart _).symm ((w n)⁻¹ • E (x.2 n)) =
    (outputChart (scale_pos L (n+1)).ne').symm
      (E (inputChart (scale_pos L (n+1)).ne'
        ((inputChart (scale_pos L (n+1)).ne').symm ((w n)⁻¹ • x.2 n))))
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact congrArg (outputChart (scale_pos L (n+1)).ne').symm
    (((E.restrictScalars ℝ).map_smul (w n)⁻¹ (x.2 n)).symm)
end


/-! ## From individual directional derivatives to the inverse function theorem -/

section
variable {L b C : ℝ} {R : ℕ → ℂ}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Space × V → Space} {v₀ : V} {w : ℕ → ℝ}

/-- Data that may be checked one scalar direction and one Fourier pair at a time.
This predicate does not require an inverse, a norm estimate or a Fréchet derivative. -/
structure DirectionalFormula (L b C : ℝ) (R : ℕ → ℂ) (w : ℕ → ℝ)
    (F : Space × V → Space) (v₀ : V) : Prop where
  mean : ∀ x : Space, HasDerivAt (fun t : ℝ => ((F (t • x, v₀)).1 : ℂ))
    (meanRaw b C R x.1) 0
  modes : ∀ (x : Space) (n : ℕ),
    HasDerivAt (fun t : ℝ => output L w n (F (t • x, v₀)))
      (formulaFive b C R n (displacements (scale L (n+1)) (input L w n x))) 0

private theorem directional {f : Space → Space} {D : Space →L[ℝ] Space}
    (hf : HasFDerivAt f D 0) (x : Space) :
    HasDerivAt (fun t : ℝ => f (t • x)) (D x) 0 := by
  have hx : HasDerivAt (fun t : ℝ => t • x) x 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const x
  exact hf.comp_hasDerivAt_of_eq 0 hx (zero_smul ℝ x).symm

theorem shape_hasFDerivAt (h : Transfer L b C R) (hw : ∀ n, 0 < w n)
    (hF : AnalyticAt ℝ F (0, v₀)) (hd : DirectionalFormula L b C R w F v₀) :
    HasFDerivAt (fun x => F (x, v₀)) (shape h).toContinuousLinearMap 0 := by
  have hin : HasFDerivAt (fun x : Space => (x, v₀)) (ContinuousLinearMap.inl ℝ Space V) 0 :=
    (hasFDerivAt_id (𝕜 := ℝ) (0 : Space)).prodMk (hasFDerivAt_const v₀ 0)
  let D := (fderiv ℝ F (0, v₀)).comp (ContinuousLinearMap.inl ℝ Space V)
  have hD : HasFDerivAt (fun x => F (x, v₀)) D 0 :=
    hF.hasStrictFDerivAt.hasFDerivAt.comp (0 : Space) hin
  have he : D = (shape h).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro x
    have hx := directional hD x
    apply output_ext L hw
    · let m := Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ Tail)
      have hm : ((D x).1 : ℂ) = meanRaw b C R x.1 :=
        (m.hasFDerivAt.comp_hasDerivAt 0 hx).unique (hd.mean x)
      exact Complex.ofReal_injective (hm.trans (shape_mean h x).symm)
    · intro n
      have ht := ((output L w n).hasFDerivAt.comp_hasDerivAt 0 hx).unique (hd.modes x n)
      exact ht.trans (shape_output h w x n).symm
  exact he ▸ hD

variable [CompleteSpace V]

/-- The projected wall exists once analyticity, the base zero and the raw
mode formula have been established. No separate inverse assumption is used. -/
theorem implicitWall_of_modes (h : Transfer L b C R) (hw : ∀ n, 0 < w n)
    (hF : AnalyticAt ℝ F (0, v₀)) (hzero : F (0, v₀) = 0)
    (hd : DirectionalFormula L b C R w F v₀) :
    ∃ (G : V → Space) (r δ : ℝ) (K : ℝ≥0), IsImplicitWall F v₀ G r δ K :=
  implicitWall_exists hF hzero (shape_hasFDerivAt h hw hF hd)
end


/-! ## A second proof of nondegeneracy for the mean -/

/-- Order-one radial energy, with J' given explicitly as a function. -/
def energy (J J' : ℝ → ℝ) (r : ℝ) : ℝ :=
  (r * J' r)^2 + (r^2 - 1) * (J r)^2

theorem energy_hasDerivAt {J J' : ℝ → ℝ} {r z : ℝ}
    (hd : HasDerivAt J (J' r) r) (hd' : HasDerivAt J' z r)
    (heq : r^2 * z + r * J' r + (r^2 - 1) * J r = 0) :
    HasDerivAt (energy J J') (2 * r * (J r)^2) r := by
  have hi := hasDerivAt_id' r
  have h := ((hi.mul hd').pow 2).add (((hi.pow 2).sub_const 1).mul (hd.pow 2))
  refine h.congr_deriv ?_
  norm_num
  linarith only [congrArg (fun t : ℝ => 2 * J' r * t) heq]

/-- The energy is strictly greater at any later positive zero. Only
simplicity at the first endpoint is required, even if there are other
zeros between the endpoints. -/
theorem zero_comparison {J J' : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hja : J a = 0) (hjb : J b = 0) (hsimple : J' a ≠ 0)
    (hd : ∀ r ∈ Icc a b, HasDerivAt J (J' r) r)
    (heq : ∀ r ∈ Icc a b, ∃ z, HasDerivAt J' z r ∧
      r^2 * z + r * J' r + (r^2 - 1) * J r = 0) :
    |a * J' a| < |b * J' b| := by
  have hder (r : ℝ) (hr : r ∈ Icc a b) :
      HasDerivAt (energy J J') (2 * r * (J r)^2) r := by
    obtain ⟨z,hz,hode⟩ := heq r hr
    exact energy_hasDerivAt (hd r hr) hz hode
  have hmono : MonotoneOn (energy J J') (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun r hr => (hder r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hder r (interior_subset hr)).differentiableAt.differentiableWithinAt)
    intro r hr
    have hm : r ∈ Icc a b := interior_subset hr
    rw [(hder r hm).deriv]
    exact mul_nonneg (mul_nonneg zero_le_two (ha.le.trans hm.1)) (sq_nonneg _)
  have hgt : energy J J' a < energy J J' b := by
    have hn : 𝓝[>] a ≤ 𝓝[≠] a := nhdsWithin_mono a (fun _ hz => ne_of_gt hz)
    have hne : ∀ᶠ t in 𝓝[>] a, J t ≠ 0 :=
      ((hd a (left_mem_Icc.mpr hab.le)).eventually_ne hsimple).filter_mono hn
    obtain ⟨t,ht,hnt⟩ :=
      ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hab)).and hne).exists
    by_contra! hle
    have hconst : energy J J' =ᶠ[𝓝 t] (fun _ => energy J J' a) := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu
      exact le_antisymm ((hmono hu (right_mem_Icc.mpr hab.le) hu.2).trans hle)
        (hmono (left_mem_Icc.mpr hab.le) hu hu.1)
    have hzero := (hasDerivAt_const t (energy J J' a)).congr_of_eventuallyEq hconst
    have htder := hder t (Ioo_subset_Icc_self ht)
    exact (mul_pos (mul_pos two_pos (ha.trans ht.1))
      (sq_pos_of_ne_zero hnt)).ne' (htder.unique hzero)
  simp only [energy, hja, hjb, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hgt
  exact sq_lt_sq.mp hgt

/-- For C=aJ'(a)/J'(b), the nonzero real coefficient follows from the
radial ODE even without using the Nicholson modulus bound. -/
theorem meanCoeff_pos_of_zeros {J J' : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hja : J a = 0) (hjb : J b = 0) (hsimple : J' a ≠ 0)
    (hd : ∀ r ∈ Icc a b, HasDerivAt J (J' r) r)
    (heq : ∀ r ∈ Icc a b, ∃ z, HasDerivAt J' z r ∧
      r^2 * z + r * J' r + (r^2 - 1) * J r = 0) :
    0 < meanCoeff b (a * J' a / J' b) := by
  have hlt := zero_comparison ha hab hja hjb hsimple hd heq
  have hpos := (abs_nonneg _).trans_lt hlt
  have hrat : |a * J' a / J' b / b| < 1 := by
    rw [div_div, mul_comm (J' b), abs_div, div_lt_one hpos]
    exact hlt
  unfold meanCoeff
  refine mul_pos (ha.trans hab) (sub_pos.mpr ?_)
  simpa only [one_pow] using
    (sq_lt_sq.mpr (show |a * J' a / J' b / b| < |(1 : ℝ)| by simpa only [abs_one]))


private theorem besselJ1_order_one {r : ℝ} (hr : r ≠ 0) :
    ∃ z, HasDerivAt (deriv besselJ1) z r ∧
      r^2 * z + r * deriv besselJ1 r + (r^2 - 1) * besselJ1 r = 0 := by
  have he : deriv besselJ1 =ᶠ[𝓝 r] (fun t => besselJ0 t - besselJ1 t / t) := by
    filter_upwards [eventually_ne_nhds hr] with t ht
    exact deriv_besselJ1 ht
  have hd := (hasDerivAt_besselJ0 r).sub ((hasDerivAt_besselJ1 hr).div (hasDerivAt_id' r) hr)
  refine ⟨_, hd.congr_of_eventuallyEq he, ?_⟩
  rw [← (hd.congr_of_eventuallyEq he).deriv]
  have h := besselJ1_ode hr
  field_simp at h
  linarith only [h]

theorem besselJ1_energy {r : ℝ} (hr : 0 < r) :
    HasDerivAt (energy besselJ1 (deriv besselJ1)) (2 * r * besselJ1 r ^ 2) r := by
  obtain ⟨z,hz,he⟩ := besselJ1_order_one hr.ne'
  exact energy_hasDerivAt (hasDerivAt_besselJ1_integral r).differentiableAt.hasDerivAt hz he

theorem besselJ1_first_two_mean :
    0 < meanCoeff besselJ1Second
      (besselJ1First * deriv besselJ1 besselJ1First / deriv besselJ1 besselJ1Second) := by
  obtain ⟨ha,hab,hja,hjb,hs,_⟩ := besselJ1_first_two
  exact meanCoeff_pos_of_zeros ha hab hja hjb hs
    (fun r _ => (hasDerivAt_besselJ1_integral r).differentiableAt.hasDerivAt)
    (fun _ hr => besselJ1_order_one (ha.trans_le hr.1).ne')


/-! ## From the Hankel data to the implicit wall -/

/-- The strict order inequality and the first-mode bound both follow
from the Nicholson integral identity. -/
theorem Transfer.ofNicholson {a b C : ℝ} {H : ℕ → ℝ → ℂ}
    (ha : 0 < a) (hab : a < b) (hn : NicholsonFormula (macdonaldMoment 0) H)
    (hl : ScaledLimit (Real.log (b/a)) (fun n => H n b / H n a))
    (hfirst : H 1 b / H 1 a = ((C/b : ℝ) : ℂ)) :
    Transfer (Real.log (b/a)) b C (fun n => H n b / H n a) where
  gap := Real.log_pos ((one_lt_div ha).mpr hab)
  radius := ha.trans hab
  strict := fun j => hn.strictAnti ha hab (Nat.lt_succ_self j)
  asymptotic := hl
  first := hfirst
  small := hn.norm_ratio_lt_one ha hab 1

/-- The first ratio is recovered from the two order-one Wronskian
evaluations, using the fact that the J-part vanishes at both endpoints. -/
theorem Transfer.ofWronskian {a b ja jb ya yb k : ℝ} {H : ℕ → ℝ → ℂ}
    (ha : 0 < a) (hab : a < b) (hn : NicholsonFormula (macdonaldMoment 0) H)
    (hl : ScaledLimit (Real.log (b/a)) (fun n => H n b / H n a))
    (hA : H 1 a = Complex.I * ya) (hB : H 1 b = Complex.I * yb)
    (hk : k ≠ 0) (hwa : a * ja * ya = k) (hwb : b * jb * yb = k) :
    Transfer (Real.log (b/a)) b (a * ja / jb) (fun n => H n b / H n a) := by
  apply Transfer.ofNicholson ha hab hn hl
  rw [hA, hB, mul_div_mul_left _ _ Complex.I_ne_zero]
  exact wronskian_ratio hk hwa hwb


/-! ## Physical trace maps on the full conformal strip -/

open ComplexConjugate

/-- Sobolev weight of the nonzero frequency m=n+1. -/
def weight (s n : ℕ) : ℝ := Real.sqrt (1 + ((n+1 : ℕ) : ℝ)^2) ^ s

theorem weight_pos (s n : ℕ) : 0 < weight s n := by unfold weight; positivity

private def majorant (s n : ℕ) : ℝ := 2 * (weight s n)⁻¹ * (n+1 : ℕ)

private theorem majorant_nonneg (s n : ℕ) : 0 ≤ majorant s n := by
  have := weight_pos s n
  unfold majorant
  positivity

private theorem majorant_summable {s : ℕ} (hs : 3 ≤ s) : Summable (majorant s) := by
  have h : Summable (fun n : ℕ => 1 / (n : ℝ)^2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  refine Summable.of_nonneg_of_le (majorant_nonneg s) ?_
    (((summable_nat_add_iff 1).mpr h).mul_left 2)
  intro n
  let m : ℝ := (n+1 : ℕ)
  have hm : 1 ≤ m := by unfold m; simp
  have hp : 0 < m := zero_lt_one.trans_le hm
  have hsq : m ≤ Real.sqrt (1 + m^2) := Real.le_sqrt_of_sq_le (by linarith)
  have hw : m^3 ≤ weight s n :=
    (pow_le_pow_left₀ hp.le hsq 3).trans (pow_le_pow_right₀ (hm.trans hsq) hs)
  change 2 * (weight s n)⁻¹ * m ≤ 2 * (1 / m^2)
  calc
    _ = 2 * (m / weight s n) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ zero_le_two
      rw [div_le_div_iff₀ (weight_pos s n) (by positivity)]
      linarith only [hw]

def traceBound (s : ℕ) : ℝ := 1 + ∑' n, majorant s n

theorem traceBound_pos (s : ℕ) : 0 < traceBound s :=
  add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg (majorant_nonneg s))

private theorem phase_norm (t : ℝ) : ‖wallPhase t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I t

private theorem phase_pow_diff (t u : ℝ) (m : ℕ) :
    ‖wallPhase t ^ m - wallPhase u ^ m‖ ≤ m * ‖wallPhase t - wallPhase u‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ]
    calc
      _ = ‖(wallPhase t ^ m - wallPhase u ^ m) * wallPhase t +
          wallPhase u ^ m * (wallPhase t - wallPhase u)‖ := by congr 1; ring
      _ ≤ _ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_pow, phase_norm, phase_norm, one_pow, Nat.cast_succ]
        linarith only [ih]

/-- Fourier coefficients of g(x+iθ), before multiplying by the phases. -/
def tracePair (L x : ℝ) (s n : ℕ) : Space →L[ℝ] Pair :=
  let z := observe (weight s) n
  let pos := (ContinuousLinearMap.snd ℝ ℂ ℂ).comp z
  let neg := Complex.conjCLE.toContinuousLinearMap.comp ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp z)
  (scale (x - 2*L) (n+1) • pos).prod (scale (-x) (n+1) • neg)

theorem tracePair_apply (L x : ℝ) (s n : ℕ) (g : Space) :
    tracePair L x s n g =
      (scale (x - 2*L) (n+1) • ((weight s n)⁻¹ • (g.2 n).2),
       scale (-x) (n+1) • conj ((weight s n)⁻¹ • (g.2 n).1)) := rfl

private theorem tracePair_bound {L x : ℝ} (hx : x ∈ Icc 0 (2 * L))
    (s n : ℕ) (g : Space) :
    ‖tracePair L x s n g‖ ≤ (weight s n)⁻¹ * ‖g‖ := by
  have hp : scale (x - 2*L) (n+1) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hx.2))
  have hn : scale (-x) (n+1) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr hx.1))
  have hg : ‖g.2 n‖ ≤ ‖g‖ :=
    (lp.norm_apply_le_norm (by simp) g.2 n).trans (le_max_right ‖g.1‖ ‖g.2‖)
  have hw := (inv_pos.mpr (weight_pos s n)).le
  rw [tracePair_apply, Prod.norm_def]
  simp only [norm_smul, Complex.norm_conj, Real.norm_of_nonneg (scale_pos _ _).le,
    Real.norm_of_nonneg hw]
  exact max_le
    ((mul_le_of_le_one_left (by positivity) hp).trans
      (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hg) hw))
    ((mul_le_of_le_one_left (by positivity) hn).trans
      (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hg) hw))

private def term (L x : ℝ) (s n : ℕ) (z : ℂ) : Space →L[ℝ] ℂ :=
  z • ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp (tracePair L x s n)) +
  conj z • ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (tracePair L x s n))

private theorem term_apply (L x : ℝ) (s n : ℕ) (z : ℂ) (g : Space) :
    term L x s n z g = z * (tracePair L x s n g).1 + conj z * (tracePair L x s n g).2 := rfl

private theorem term_bound {L x : ℝ} (hx : x ∈ Icc 0 (2 * L))
    (s n : ℕ) (z : ℂ) : ‖term L x s n z‖ ≤ 2 * (weight s n)⁻¹ * ‖z‖ := by
  have hw := weight_pos s n
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro g
  rw [term_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_conj, ← mul_add]
  have hp := tracePair_bound hx s n g
  rw [Prod.norm_def, max_le_iff] at hp
  exact (mul_le_mul_of_nonneg_left (add_le_add hp.1 hp.2) (norm_nonneg z)).trans_eq (by ring)

private def harmonic (L x : ℝ) (s : ℕ) (t : ℝ) (n : ℕ) : Space →L[ℝ] ℂ :=
  term L x s n (wallPhase t ^ (n+1))

private theorem harmonic_bound {L x : ℝ} (hx : x ∈ Icc 0 (2 * L))
    (s : ℕ) (t : ℝ) (n : ℕ) : ‖harmonic L x s t n‖ ≤ majorant s n := by
  refine (term_bound hx s n _).trans ?_
  rw [norm_pow, phase_norm, one_pow]
  have hw := weight_pos s n
  exact mul_le_mul_of_nonneg_left (by simp) (by positivity)

private theorem harmonic_summable {L x : ℝ} (hx : x ∈ Icc 0 (2 * L))
    {s : ℕ} (hs : 3 ≤ s) (t : ℝ) : Summable (harmonic L x s t) :=
  Summable.of_norm_bounded (majorant_summable hs) (harmonic_bound hx s t)

/-- Point evaluation in the strip. At x=0 this is the physical inner trace,
at x=L the trace on the second wall. The sum converges in operator norm. -/
def ev (L x : ℝ) (s : ℕ) (t : ℝ) : Space →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ Tail) + ∑' n, harmonic L x s t n

theorem ev_apply {L x : ℝ} {s : ℕ} (hx : x ∈ Icc 0 (2 * L)) (hs : 3 ≤ s)
    (t : ℝ) (g : Space) :
    ev L x s t g = (g.1 : ℂ) + ∑' n, (wallPhase t ^ (n+1) * (tracePair L x s n g).1 +
      conj (wallPhase t ^ (n+1)) * (tracePair L x s n g).2) := by
  exact congrArg (fun z => (g.1 : ℂ) + z)
    ((ContinuousLinearMap.apply ℝ ℂ g).map_tsum (harmonic_summable hx hs t))

theorem ev_bound {L x : ℝ} {s : ℕ} (hx : x ∈ Icc 0 (2 * L)) (hs : 3 ≤ s)
    (t : ℝ) (g : Space) : ‖ev L x s t g‖ ≤ traceBound s * ‖g‖ := by
  have hn := Summable.of_nonneg_of_le (fun n => norm_nonneg _)
    (harmonic_bound hx s t) (majorant_summable hs)
  have hsum := (norm_tsum_le_tsum_norm hn).trans
    (hn.tsum_le_tsum (harmonic_bound hx s t) (majorant_summable hs))
  have hmean : ‖(g.1 : ℂ)‖ ≤ ‖g‖ := by rw [Complex.norm_real]; exact le_max_left _ _
  unfold ev traceBound
  rw [add_apply, add_mul, one_mul]
  exact (norm_add_le _ _).trans (add_le_add hmean
    (((∑' n, harmonic L x s t n).le_opNorm g).trans
      (mul_le_mul_of_nonneg_right hsum (norm_nonneg g))))

theorem ev_lipschitz {L x : ℝ} {s : ℕ} (hx : x ∈ Icc 0 (2 * L)) (hs : 3 ≤ s)
    (t u : ℝ) (g : Space) :
    ‖ev L x s t g - ev L x s u g‖ ≤ traceBound s * ‖g‖ * ‖wallPhase t - wallPhase u‖ := by
  have hd (n : ℕ) : ‖harmonic L x s t n - harmonic L x s u n‖ ≤
      majorant s n * ‖wallPhase t - wallPhase u‖ := by
    have he : harmonic L x s t n - harmonic L x s u n =
        term L x s n (wallPhase t^(n+1) - wallPhase u^(n+1)) := by
      apply ContinuousLinearMap.ext
      intro y
      simp only [sub_apply, harmonic, term_apply, map_sub]
      ring
    rw [he]
    have hw := weight_pos s n
    exact (term_bound hx s n _).trans
      ((mul_le_mul_of_nonneg_left (phase_pow_diff t u (n+1)) (by positivity)).trans_eq
        (mul_assoc _ _ _).symm)
  have hm := (majorant_summable hs).mul_right ‖wallPhase t - wallPhase u‖
  have hn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hd hm
  have hsum := (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum hd hm)
  rw [tsum_mul_right] at hsum
  rw [← sub_apply, ev, ev, add_sub_add_left_eq_sub,
    ← (harmonic_summable hx hs t).tsum_sub (harmonic_summable hx hs u)]
  refine (ContinuousLinearMap.le_opNorm _ g).trans
    ((mul_le_mul_of_nonneg_right hsum (norm_nonneg g)).trans ?_)
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)) (norm_nonneg _)


/-! ## Action of rotations on the same two physical traces -/

/-- The trace coefficients are the actual Laurent coefficients transported
from the inner endpoint by exp(±m x), with no independent outer data. -/
theorem tracePair_input (L x : ℝ) (s n : ℕ) (g : Space) :
    tracePair L x s n g =
      (scale x (n+1) • (input L (weight s) n g).1,
       scale (-x) (n+1) • (input L (weight s) n g).2) := by
  have hp : scale (x - 2*L) (n+1) = scale x (n+1) / scale L (n+1)^2 := by
    unfold scale
    rw [sq, ← Real.exp_add, ← Real.exp_sub]
    congr 1
    ring
  rw [tracePair_apply, input_apply, hp]
  apply Prod.ext
  · change (scale x (n+1) / scale L (n+1)^2) • ((weight s n)⁻¹ • (g.2 n).2) =
      scale x (n+1) • (((weight s n)⁻¹ • (g.2 n).2) / (scale L (n+1) : ℂ)^2)
    simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_pow]
    ring
  · rfl

private def rotateTail (α : ℝ) (z : Tail) : Tail :=
  ⟨fun n => conj (wallPhase α)^(n+1) • z n, by
    apply (lp.memℓp z).mono'
    intro n
    rw [norm_smul, norm_pow, Complex.norm_conj, phase_norm, one_pow, one_mul]⟩

/-- In the packed pair, both entries acquire the same phase. -/
def rotate (α : ℝ) (g : Space) : Space := (g.1, rotateTail α g.2)

theorem rotate_norm (α : ℝ) (g : Space) : ‖rotate α g‖ = ‖g‖ := by
  have h (n : ℕ) : ‖rotateTail α g.2 n‖ = ‖g.2 n‖ := by
    change ‖conj (wallPhase α)^(n+1) • g.2 n‖ = _
    rw [norm_smul, norm_pow, Complex.norm_conj, phase_norm, one_pow, one_mul]
  have ht : ‖rotateTail α g.2‖ = ‖g.2‖ := le_antisymm
    (lp.norm_mono (by simp) (fun n => (h n).le))
    (lp.norm_mono (by simp) (fun n => (h n).ge))
  simp only [rotate, Prod.norm_def, ht]

private theorem phase_sub (θ α : ℝ) : wallPhase (θ-α) = wallPhase θ * conj (wallPhase α) := by
  apply mul_right_cancel₀ (Complex.exp_ne_zero ((α : ℂ) * Complex.I))
  change wallPhase (θ-α) * wallPhase α = wallPhase θ * conj (wallPhase α) * wallPhase α
  rw [mul_assoc, wallPhase_conj_mul, mul_one]
  unfold wallPhase
  rw [← Complex.exp_add, Complex.ofReal_sub]
  congr 1
  ring

theorem ev_shift {L x : ℝ} {s : ℕ} (hx : x ∈ Icc 0 (2*L)) (hs : 3 ≤ s)
    (α θ : ℝ) (g : Space) : ev L x s θ (rotate α g) = ev L x s (θ-α) g := by
  rw [ev_apply hx hs, ev_apply hx hs, phase_sub]
  apply congrArg (fun z => (g.1 : ℂ) + z)
  apply tsum_congr
  intro n
  have hr : (rotate α g).2 n = conj (wallPhase α)^(n+1) • g.2 n := rfl
  simp only [tracePair_apply, hr, Prod.smul_fst, Prod.smul_snd,
    Complex.real_smul, smul_eq_mul, mul_pow, map_mul, map_pow,
    Complex.conj_ofReal, starRingEnd_self_apply]
  ring


/-- A single implicit solution works at both physical heights. Freeze the
incident field before checking the rotation covariance of the equation. -/
theorem analytic_wall {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Space × V → Space} {G : V → Space} {v₀ : V} {r δ : ℝ} {K : ℝ≥0}
    (hG : IsImplicitWall F v₀ G r δ K)
    {v : ℝ → V} (hv₀ : v 0 ∈ Metric.ball v₀ δ) (hv : AnalyticAt ℝ v 0)
    (hcov : ∀ᶠ α in 𝓝 (0 : ℝ), ∀ y, ‖y‖ < r → F (y, v 0) = 0 → F (rotate α y, v α) = 0)
    {L x : ℝ} {s : ℕ} (hx : x ∈ Icc 0 (2*L)) (hs : 3 ≤ s) (a : ℝ) :
    AnalyticOnNhd ℝ (recoveredWall a (ev L x s) (G (v 0))) univ := by
  let solves : V → Space → Prop := fun w y => ‖y‖ < r ∧ F (y,w) = 0
  have hsmall : ‖G (v 0)‖ < r :=
    (hG.small _ hv₀).trans (half_lt_self hG.shape_pos)
  have hsol : solves (v 0) (G (v 0)) := ⟨hsmall, hG.projected_zero _ hv₀⟩
  have hu : ∀ᶠ w in 𝓝 (v 0), ∀ y, ‖y‖ < r → solves w y → G w = y := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hv₀] with w hw
    exact fun y hy h => hG.unique w hw y hy h.2
  have hc : ∀ᶠ α in 𝓝 (0 : ℝ), ∀ y, solves (v 0) y → solves (v α) (rotate α y) := by
    filter_upwards [hcov] with α hα
    exact fun y h => ⟨(rotate_norm α y).trans_lt h.1, hα y h.1 h.2⟩
  exact recoveredWall_analytic hv (hG.analytic _ hv₀) hsol hsmall hu rotate_norm hc a
    (ev L x s) (fun α θ => ev_shift hx hs α θ _)

end FPW.ModeBanach

