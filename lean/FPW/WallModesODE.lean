import FPW.WallModes
import FPW.WallCauchy
import FPW.RegularSeries

/-!
# From a classical real-cylinder solution to the weighted inverse

The integration in the angular variable is always on one period. Compact
interior rectangles permit radial differentiation. The potential is expanded,
while the unknown field is kept as a bounded function inside the integral.
-/

noncomputable section

namespace FPW.WallModes

open Set Filter Topology MeasureTheory AddCircle
open scoped Real
open RegularFourier

local instance : Fact (0 < (2 : ℝ) * π) := ⟨by positivity⟩

variable {U V Ux Uxx Ut Utt : Function2} {T L a x : ℝ} {q : ℕ} {g : ModeBanach.Space}

theorem continuous_slice {S : Set ℝ}
    (h : ContinuousOn (Function.uncurry U) (S ×ˢ univ)) (hx : x ∈ S) :
    Continuous (U x) :=
  h.comp_continuous (f := fun t => (x,t)) (by fun_prop) (fun _ => ⟨hx, trivial⟩)

theorem continuous_column {S : Set ℝ}
    (h : ContinuousOn (Function.uncurry U) (S ×ˢ univ)) (t : ℝ) :
    ContinuousOn (fun y => U y t) S :=
  h.comp (f := fun y => (y,t)) (by fun_prop) (fun _ hy => ⟨hy, trivial⟩)

theorem rectangle_bound {S : Set ℝ} (hc : IsCompact S)
    (h : ContinuousOn (Function.uncurry U) (S ×ˢ univ)) :
    ∃ B : ℝ, ∀ x ∈ S, ∀ t ∈ Icc 0 (2*π), ‖U x t‖ ≤ B := by
  obtain ⟨B,hB⟩ := (hc.prod (isCompact_Icc (a := (0 : ℝ)) (b := 2*π))).exists_bound_of_continuousOn
    (h.mono (Set.prod_mono (Set.Subset.refl _) (Set.subset_univ _)))
  exact ⟨B, fun x hx t ht => hB (x,t) ⟨hx,ht⟩⟩

private theorem period_inclusion : uIoc 0 (2*π) ⊆ Icc 0 (2*π) := by
  rw [uIoc_of_le (by positivity : (0 : ℝ) ≤ 2*π)]
  exact Ioc_subset_Icc_self

theorem mode_bounded {S : Set ℝ} (hc : IsCompact S)
    (h : ContinuousOn (Function.uncurry U) (S ×ˢ univ)) :
    ∃ B : ℝ, ∀ n, ∀ x ∈ S, ‖mode U n x‖ ≤ B := by
  obtain ⟨B,hB⟩ := rectangle_bound hc h
  refine ⟨B, fun n x hx => ?_⟩
  have hb : ∀ t ∈ uIoc 0 (2*π), ‖weight n t * U x t‖ ≤ B := by
    intro t ht
    rw [norm_mul, norm_weight, one_mul]
    exact hB x hx t (period_inclusion ht)
  rw [mode, mean, norm_div, Complex.norm_real, Real.norm_eq_abs,
    div_le_iff₀ (by positivity : (0 : ℝ) < |2*π|)]
  simpa only [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const hb

theorem mode_continuous {S : Set ℝ} (hc : IsCompact S)
    (h : ContinuousOn (Function.uncurry U) (S ×ˢ univ)) (n : ℤ) :
    ContinuousOn (mode U n) S := by
  obtain ⟨B,hB⟩ := rectangle_bound hc h
  unfold mode mean
  simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2*π)]
  apply ContinuousOn.div_const
  refine MeasureTheory.continuousOn_of_dominated (F := fun x t => weight n t * U x t)
    (bound := fun _ => B) ?_ ?_ (integrable_const _) ?_
  · exact fun _ hx => ((continuous_weight n).mul (continuous_slice h hx)).aestronglyMeasurable
  · intro x hx
    refine ae_restrict_of_forall_mem measurableSet_Ioc ?_
    intro t ht
    rw [norm_mul, norm_weight, one_mul]
    exact hB x hx t (Ioc_subset_Icc_self ht)
  · exact .of_forall fun t => continuousOn_const.mul (continuous_column h t)

/-- Differentiation has no endpoint hypothesis. All domination comes from
a compact rectangle strictly within the open cylinder. -/
theorem mode_deriv (n : ℤ) (hx : x ∈ Ioo 0 T)
    (hU : ContinuousOn (Function.uncurry U) (region T))
    (hV : ContinuousOn (Function.uncurry V) (region T))
    (hd : ∀ y ∈ Ioo 0 T, ∀ t, HasDerivAt (fun r => U r t) (V y t) y) :
    HasDerivAt (mode U n) (mode V n x) x := by
  obtain ⟨c, hc, hcx⟩ := exists_between hx.1
  obtain ⟨b, hxb, hb⟩ := exists_between hx.2
  have hsub : Icc c b ⊆ Ioo 0 T := fun _ hy => ⟨hc.trans_le hy.1, hy.2.trans_lt hb⟩
  have hn := Icc_mem_nhds hcx hxb
  obtain ⟨B,hB⟩ := rectangle_bound isCompact_Icc
    (hV.mono (Set.prod_mono hsub (Set.Subset.refl univ)))
  have hcU {y : ℝ} (hy : y ∈ Ioo 0 T) : Continuous (fun t => weight n t * U y t) :=
    (continuous_weight n).mul (continuous_slice hU hy)
  have hcV : Continuous (fun t => weight n t * V x t) :=
    (continuous_weight n).mul (continuous_slice hV hx)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y t => weight n t * U y t) (F' := fun y t => weight n t * V y t)
    (bound := fun _ => B) (a := 0) (b := 2*π) (μ := volume) hn ?_
    ((hcU hx).intervalIntegrable _ _) hcV.aestronglyMeasurable ?_
    (continuous_const.intervalIntegrable _ _) ?_).2.div_const ((2*π : ℝ) : ℂ)
  · filter_upwards [hn] with y hy
    exact (hcU (hsub hy)).aestronglyMeasurable
  · exact .of_forall fun t ht y hy => by
      rw [norm_mul, norm_weight, one_mul]
      exact hB y hy t (period_inclusion ht)
  · exact .of_forall fun t _ y hy => (hd y (hsub hy) t).const_mul (weight n t)

theorem mean_eq_fourierCoeff {f : ℝ → ℂ} {Z : LogTheta → ℂ}
    (hZ : ∀ t : ℝ, Z t = f t) (n : ℤ) :
    mean n f = fourierCoeff Z n := by
  rw [mean, fourierCoeff_eq_intervalIntegral _ _ 0, zero_add, Complex.real_smul,
    one_div, Complex.ofReal_inv, div_eq_mul_inv, mul_comm]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [smul_eq_mul, fourier_osc, Int.cast_neg, hZ]
  rfl

theorem trace_of_periodic {f : ℝ → ℂ} (h : Continuous f)
    (hp : Function.Periodic f (2*π)) :
    ∃ Z : C(LogTheta, ℂ), ∀ t : ℝ, Z t = f t := by
  have he : liftIoc (2*π) 0 f = hp.lift := by
    funext y
    let t : ℝ := (equivIoc (2*π) 0 y).val
    have hty : (t : LogTheta) = y := coe_equivIoc
    change f t = hp.lift y
    exact (hp.lift_coe t).symm.trans (congrArg hp.lift hty)
  have hc := liftIoc_zero_continuous hp.eq.symm h.continuousOn
  rw [he] at hc
  exact ⟨⟨hp.lift, hc⟩, hp.lift_coe⟩

theorem Cylinder.trace (h : Cylinder L a q g U Ux Uxx Ut Utt)
    (hx : x ∈ Icc 0 (2*L)) {F : ℂ → ℂ}
    (he : ∀ t, U x t = F (WallSolution.point L a q g x t)) :
    WallSolution.Trace L a q g F (mode U) x := by
  obtain ⟨Z, hZ⟩ := trace_of_periodic (continuous_slice h.cont hx) (h.period x hx)
  exact ⟨Z, fun t => (hZ t).trans (he t), fun n => (mean_eq_fourierCoeff hZ n).symm⟩

private theorem phase_shift (n j : ℤ) (t : ℝ) :
    weight n t * wallPhase t ^ j = weight (n-j) t := by
  unfold weight wallPhase oscExp
  rw [← Complex.exp_int_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Multiply under the integral by an absolutely convergent Fourier
series. The unexpanded factor need only be continuous. -/
theorem convolution_mean {c : ℤ → ℂ} {V : ℝ → ℂ} (n : ℤ)
    (hc : Summable (fun j => ‖c j‖))
    (hv : ∀ t, HasSum (fun j => c j * wallPhase t ^ j) (V t))
    {f : ℝ → ℂ} (hf : Continuous f) :
    mean n (fun t => V t * f t) = ∑' j, c j * mean (n-j) f := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 2*π)).exists_bound_of_continuousOn
    hf.continuousOn
  let A := fun (j : ℤ) (t : ℝ) => c j * (weight (n-j) t * f t)
  have hs (t : ℝ) : HasSum (fun j => A j t) (weight n t * (V t * f t)) := by
    have h := ((hv t).mul_right (f t)).mul_left (weight n t)
    have he (j : ℤ) : A j t = weight n t * (c j * wallPhase t ^ j * f t) := by
      unfold A
      rw [← phase_shift]
      ring
    simpa only [he] using h
  have hi : HasSum (fun j => ∫ t in (0 : ℝ)..2*π, A j t)
      (∫ t in (0 : ℝ)..2*π, weight n t * (V t * f t)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (F := A) (fun j _ => ‖c j‖ * B) ?_ ?_ ?_ ?_ ?_
    · exact fun j => (continuous_const.mul ((continuous_weight (n-j)).mul hf)).aestronglyMeasurable
    · intro j
      exact .of_forall fun t ht => by
        simp only [A, norm_mul, norm_weight, one_mul]
        exact mul_le_mul_of_nonneg_left (hB t (period_inclusion ht)) (norm_nonneg _)
    · exact .of_forall (fun _ _ => hc.mul_right B)
    · exact intervalIntegrable_const
    · exact .of_forall (fun t _ => hs t)
  have h := (hi.div_const ((2*π : ℝ) : ℂ)).tsum_eq.symm
  simpa only [mean, A, intervalIntegral.integral_const_mul, mul_div_assoc] using h

def density (a : ℝ) (v : ℤ → ℂ) (x t : ℝ) : ℂ :=
  ((‖WarpCylinder.P₁ a v (WarpCylinder.coord x t)‖^2 : ℝ) : ℂ)

theorem potential_mean (hL : 0 < L) (hq : 4 ≤ q) (a : ℝ) (g : ModeBanach.Space)
    (hx : x ∈ Icc 0 (2*L)) (n : ℤ) (hU : Continuous (U x)) :
    mean n (fun t => density a (WarpCylinder.coeff L q g) x t * U x t) =
      stripAngularProduct (stripPotential a (WarpCylinder.coeff L q g)) (mode U) n x := by
  have hg := WarpCylinder.coeff_shapeData hL.le q g
  have ht := WallSolution.length_pos hL
  have hs : 1 ≤ q-1 := by omega
  have hg' : shapeData (2*L) (q-1+1) (WarpCylinder.coeff L q g) := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]
    exact hg
  have hc := (stripPotential_bound ht hs a hg').1
  have ha : Summable (fun j => ‖stripPotential a (WarpCylinder.coeff L q g) j x‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (stripAbs_point hc hx)
      (stripAbs_summable ht hs hc)
  refine convolution_mean n ha ?_ hU
  intro t
  have h := WarpCylinder.P_potential_fourier a hg hq (WarpCylinder.coord_mem hx t)
  simp only [WarpCylinder.coord_re, WarpCylinder.coord_im] at h
  exact h

private theorem angular_period {f h : ℝ → ℂ}
    (hp : Function.Periodic f (2*π)) (hd : ∀ t, HasDerivAt f (h t) t) :
    h (2*π) = h 0 := by
  have hx : HasDerivAt (fun t => f (t + 2*π)) (h (2*π)) (0:ℝ) := by
    simpa only [Function.comp_def, zero_add, one_smul] using
      (hd (0 + 2*π)).scomp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).add_const (2*π))
  have he : (fun t => f (t + 2*π)) = f := funext hp
  rw [he] at hx
  exact hx.unique (hd 0)

theorem Cylinder.angular_mean (h : Cylinder L a q g U Ux Uxx Ut Utt)
    (hx : x ∈ Ioo 0 (2*L)) (n : ℤ) :
    mean n (Utt x) = -(stripFreq n ^ 2 • mode U n x) := by
  have hp := h.period x (Ioo_subset_Icc_self hx)
  have h₁ := mean_deriv n (h.deriv_t x hx) (continuous_slice h.cont_t hx) hp.eq
  have h₂ := mean_deriv n (h.deriv_tt x hx) (continuous_slice h.cont_tt hx)
    (angular_period hp (h.deriv_t x hx))
  rw [h₂, h₁, mode, stripFreq_eq, sq_abs, Complex.real_smul, Complex.ofReal_pow,
    Complex.ofReal_intCast]
  linear_combination ((n : ℂ)^2 * mean n (U x)) * Complex.I_sq

theorem Cylinder.radial_ode (h : Cylinder L a q g U Ux Uxx Ut Utt)
    (hL : 0 < L) (hq : 4 ≤ q) (hx : x ∈ Ioo 0 (2*L)) (n : ℤ) :
    HasDerivAt (mode Ux n)
      (stripFreq n ^ 2 • mode U n x -
        stripAngularProduct (stripPotential a (WarpCylinder.coeff L q g)) (mode U) n x) x := by
  refine (mode_deriv n hx h.cont_x h.cont_xx h.deriv_xx).congr_deriv ?_
  have hp := potential_mean hL hq a g (Ioo_subset_Icc_self hx) n
    (U := U) (continuous_slice h.cont (Ioo_subset_Icc_self hx))
  have he : (fun t => density a (WarpCylinder.coeff L q g) x t * U x t) =
      fun t => (-1 : ℂ) * (Uxx x t + Utt x t) := by
    funext t
    have hpde := h.equation x hx t
    rw [Complex.real_smul] at hpde
    unfold density
    linear_combination hpde
  rw [he, mean_mul, mean_add _ (continuous_slice h.cont_xx hx) (continuous_slice h.cont_tt hx),
    h.angular_mean hx n] at hp
  rw [← hp, mode, neg_one_mul]
  abel

/-- Physical cylinder theorem. The field is bounded by compactness of a
single period. At x = 0 only the Dirichlet value is used. -/
theorem Cylinder.physical (h : Cylinder L a q g U Ux Uxx Ut Utt) (hL : 0 < L)
    (hq : 4 ≤ q) (hzero : ∀ t, U 0 t = 0) :
    WallSolution.Physical L a q g (mode U) (mode Ux) := by
  have hsub : region (2*L) ⊆ closedRegion (2*L) :=
    Set.prod_mono Ioo_subset_Icc_self (Set.Subset.refl _)
  refine ⟨mode_continuous isCompact_Icc h.cont, mode_bounded isCompact_Icc h.cont,
    fun n => ?_, fun n _ hx => mode_deriv n hx (h.cont.mono hsub) h.cont_x h.deriv_x,
    fun n _ hx => h.radial_ode hL hq hx n⟩
  simp [mode, mean, hzero]

/-- Continuity of the outer velocity on a collar suffices, independently
of any behavior of the velocity at the inner endpoint. -/
theorem terminal_continuous {c : ℝ} (hc : c < 2*L)
    (h : ContinuousOn (Function.uncurry Ux) (Icc c (2*L) ×ˢ univ)) (n : ℤ) :
    ContinuousWithinAt (mode Ux n) (Ioc 0 (2*L)) (2*L) := by
  have hh := mode_continuous isCompact_Icc h n (2*L) (show 2*L ∈ Icc c (2*L) from ⟨hc.le, le_rfl⟩)
  apply hh.mono_of_mem_nhdsWithin
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hc),
    self_mem_nhdsWithin] with x hx hx'
  exact ⟨hx, hx'.2⟩

theorem Cylinder.terminal (h : Cylinder L a q g U Ux Uxx Ut Utt) (hL : 0 < L)
    (hq : 4 ≤ q) (hzero : ∀ t, U 0 t = 0)
    {c : ℝ} (hc : c < 2*L) (hvel : ContinuousOn (Function.uncurry Ux) (Icc c (2*L) ×ˢ univ))
    {z : StripEndpoint} (hz : StripPacked.endpoint q z = (fun n => mode U n (2*L))) (K : ℕ) :
    WallSolution.Terminal L a q K g z (mode U) (mode Ux) :=
  ⟨h.physical hL hq hzero, hz, fun n _ => terminal_continuous hc hvel n⟩

end FPW.WallModes
