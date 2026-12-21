import FPW.StripInverse
import FPW.WallProjection

/-!
The modal flux on the real cylinder.  All differential equations are required
only on the open strip.  At the inner end only the field itself has prescribed
trace.  No summability of the normal derivative is assumed.
-/

noncomputable section

namespace FPW.WallFlux

open Set Filter Topology MeasureTheory
open scoped ComplexConjugate
open WallProjection

variable {T L : ℝ} {s : ℕ}

/-- The Fourier coefficients of a squared modulus have the required symmetry. -/
theorem potential_real (a : ℝ) (g : ℤ → ℂ) (n : ℤ) (x : ℝ) :
    stripPotential a g (-n) x = conj (stripPotential a g n x) := by
  unfold stripPotential stripProduct stripConjugate
  rw [Complex.conj_tsum, ← (Equiv.addRight n).tsum_eq
    (fun k => conj (stripPprime a g k x * conj (stripPprime a g (-(n-k)) x)))]
  apply tsum_congr
  intro k
  change _ = conj (stripPprime a g (k+n) x * conj (stripPprime a g (-(n-(k+n))) x))
  rw [show -(-n-k) = k+n by omega, show -(n-(k+n)) = k by omega,
    map_mul, starRingEnd_apply, starRingEnd_apply, starRingEnd_apply, star_star, mul_comm]

/-- Hermitian convolution.  The double series is absolutely convergent because
the two field factors are in ℓ¹ and the potential coefficients are bounded. -/
theorem convolution_im_zero (u b : ℤ → ℂ) {M : ℝ}
    (hu : Summable fun n => ‖u n‖) (hb : ∀ n, ‖b n‖ ≤ M)
    (hsym : ∀ n, b (-n) = conj (b n)) :
    HasSum (fun n => -(conj (u n) * (∑' k, b k * u (n - k))).im) 0 := by
  let f : ℤ → ℤ → ℂ := fun n j => conj (u n) * (b (n-j) * u j)
  have hsum : Summable (Function.uncurry f) := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
      ((hu.mul_norm hu).mul_left M)
    rintro ⟨n,j⟩
    simp only [Function.uncurry, f, norm_mul, Complex.norm_conj]
    calc
      _ ≤ ‖u n‖ * (M * ‖u j‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _))
          (norm_nonneg _)
      _ = _ := by ring
  have hsym' (n j : ℤ) : conj (f n j) = f j n := by
    unfold f
    rw [map_mul, map_mul, starRingEnd_self_apply, ← hsym, neg_sub]
    ring
  have hreal : conj (∑' n, ∑' j, f n j) = ∑' n, ∑' j, f n j := by
    simp only [Complex.conj_tsum, hsym']
    exact hsum.tsum_comm
  have him : (∑' n, ∑' j, f n j).im = 0 := by
    have h := congrArg Complex.im hreal
    rw [Complex.conj_im] at h
    linarith
  have hrow (n : ℤ) : conj (u n) * (∑' k, b k * u (n - k)) = ∑' j, f n j := by
    rw [← (Equiv.subLeft n).tsum_eq (fun k => b k * u (n-k))]
    simp only [Equiv.subLeft_apply, sub_sub_cancel, f, tsum_mul_left]
  have ho : HasSum (fun n => ∑' j, f n j) (∑' n, ∑' j, f n j) := hsum.prod.hasSum
  have hv : HasSum (fun n => (∑' j, f n j).im) (∑' n, ∑' j, f n j).im :=
    ho.map Complex.imCLM Complex.imCLM.continuous
  simp only [hrow]
  rw [him] at hv
  simpa only [neg_zero] using hv.neg

private theorem source_continuous {u w : ℝ → ℂ}
    (hu : ContinuousOn u (Icc 0 T)) (hw : ContinuousOn w (Icc 0 T)) :
    ContinuousOn (fun x => -(conj (u x) * w x).im) (Icc 0 T) :=
  (Complex.imCLM.continuous.comp_continuousOn
    ((Complex.conjCLE.continuous.comp_continuousOn hu).mul hw)).neg

private theorem current_derivative {u v : ℝ → ℂ} {w : ℂ} {x m : ℝ}
    (hu : HasDerivAt u (v x) x)
    (hv : HasDerivAt v (m ^ 2 • u x - w) x) :
    HasDerivAt (fun t => (conj (u t) * v t).im) (-(conj (u x) * w).im) x := by
  have huc : HasDerivAt (fun t => conj (u t)) (conj (v x)) x :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hu
  have hid :
      (conj (v x) * v x + conj (u x) * (m ^ 2 • u x - w)).im =
        -(conj (u x) * w).im := by
    simp only [Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [← hid]
  exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (huc.mul hv)

/-- Integration for one mode.  The equation first extends the velocity
continuously to the endpoint.  The inner trace then nullifies that term. -/
theorem mode_integral (hL : 0 < L) (hLT : L < T) {u v w : ℝ → ℂ} (m : ℝ)
    (hu : ContinuousOn u (Icc 0 T)) (hw : ContinuousOn w (Icc 0 T)) (h0 : u 0 = 0)
    (hu' : ∀ x ∈ Ioo 0 T, HasDerivAt u (v x) x)
    (hv' : ∀ x ∈ Ioo 0 T, HasDerivAt v (m ^ 2 • u x - w x) x) :
    (∫ x in (0 : ℝ)..L, -(conj (u x) * w x).im) = (conj (u L) * v L).im := by
  obtain ⟨z, hz, he⟩ := StripPacked.extend_mode_derivative (hL.trans hLT)
    ((continuousOn_const.smul hu).sub hw) hv'
  have hsub : Icc 0 L ⊆ Icc 0 T := Icc_subset_Icc_right hLT.le
  have hc : ContinuousOn (fun t => (conj (u t) * z t).im) (Icc 0 L) :=
    (Complex.imCLM.continuous.comp_continuousOn
      ((Complex.conjCLE.continuous.comp_continuousOn hu).mul hz)).mono hsub
  have hd (x : ℝ) (hx : x ∈ Ioo 0 L) :
      HasDerivAt (fun t => (conj (u t) * z t).im) (-(conj (u x) * w x).im) x := by
    have hx' : x ∈ Ioo 0 T := ⟨hx.1, hx.2.trans hLT⟩
    apply (current_derivative (hu' x hx') (hv' x hx')).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hx'] with t ht
    rw [he ht]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL.le hc hd
    (((source_continuous hu hw).mono hsub).intervalIntegrable_of_Icc hL.le)]
  simp [h0, he (show L ∈ Ioo 0 T from ⟨hL, hLT⟩)]

/-- A direct ℓ¹ majorant on the whole real cylinder. -/
private theorem mode_bound (hT : 0 < T) (hs : 1 ≤ s)
    {u : ℤ → ℝ → ℂ} (hu : stripB T s u) (n : ℤ) {x : ℝ} (hx : x ∈ Icc 0 T) :
    ‖u n x‖ ≤ ∑' j, stripAbs T u j :=
  (stripAbs_point hu hx n).trans ((stripAbs_summable hT hs hu).le_tsum n
    (fun j _ => stripModeSup_nonneg hT (stripFreq j) (hu.1 j)))

private theorem order_lower (hT : 0 < T)
    {u : ℤ → ℝ → ℂ} (hu : stripB T (s+1) u) : stripB T s u := by
  refine (stripB_bound (t := s) hT zero_le_one hu hu.1 ?_).1
  intro n
  rw [one_mul]
  unfold stripColumn
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
    (pow_nonneg (zero_le_one.trans (stripBracket_one_le n)) _) (stripBracket_one_le n))
    (stripModeSup_nonneg hT _ (hu.1 n))

/-- Sum the modal currents in the interior.  The majorant controls the
integrated right hand side directly and yields a genuine HasSum. -/
theorem flux_zero (hL : 0 < L) (hLT : L < T) (hs : 1 ≤ s)
    {c u du : ℤ → ℝ → ℂ} (hc : stripB T s c)
    (hreal : ∀ n x, x ∈ Icc 0 T → c (-n) x = conj (c n x))
    (hu : stripB T (s+1) u) (h0 : ∀ n, u n 0 = 0)
    (hu' : ∀ n x, x ∈ Ioo 0 T → HasDerivAt (u n) (du n x) x)
    (hdu : ∀ n x, x ∈ Ioo 0 T → HasDerivAt (du n)
      (stripFreq n ^ 2 • u n x - stripAngularProduct c u n x) x) :
    HasSum (fun n => (conj (u n L) * du n L).im) 0 := by
  have hT := hL.trans hLT
  have hus := order_lower hT hu
  let w := stripAngularProduct c u
  have hw : stripB T s w := ((stripProduct_bound s hs).choose_spec.2 hT hc hus).1
  let B := ∑' j, stripAbs T w j
  have hsub : Set.uIoc 0 L ⊆ Icc 0 T := by
    rw [uIoc_of_le hL.le]
    exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hLT.le)
  have hint :
      HasSum (fun n => ∫ x in (0 : ℝ)..L, -(conj (u n x) * w n x).im)
        (∫ _ in (0 : ℝ)..L, (0 : ℝ)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (F := fun n x => -(conj (u n x) * w n x).im)
      (fun n _ => stripAbs T u n * B) ?_ ?_ ?_ ?_ ?_
    · exact fun n => ((source_continuous (hu.1 n) (hw.1 n)).mono hsub).aestronglyMeasurable
        measurableSet_uIoc
    · intro n
      apply ae_of_all
      intro x hx
      rw [norm_neg, Real.norm_eq_abs]
      refine (Complex.abs_im_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (stripAbs_point hus (hsub hx) n) (mode_bound hT hs hw n (hsub hx))
        (norm_nonneg _) (stripModeSup_nonneg hT _ (hu.1 n))
    · exact ae_of_all _ (fun _ _ => (stripAbs_summable hT hs hus).mul_right B)
    · exact intervalIntegrable_const
    · apply ae_of_all
      intro x hx
      have su : Summable (fun n => ‖u n x‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (stripAbs_point hus (hsub hx))
          (stripAbs_summable hT hs hus)
      exact convolution_im_zero (fun n => u n x) (fun n => c n x) su
        (fun n => mode_bound hT hs hc n (hsub hx)) (fun n => hreal n x (hsub hx))
  have heq (n : ℤ) :
      (∫ x in (0 : ℝ)..L, -(conj (u n x) * w n x).im) = (conj (u n L) * du n L).im :=
    mode_integral hL hLT (stripFreq n) (hu.1 n) (hw.1 n) (h0 n) (hu' n) (hdu n)
  simpa only [intervalIntegral.integral_zero, heq] using hint

/-- The pullback potential is the squared modulus of the derivative. -/
theorem shape_flux_zero (hL : 0 < L) (hLT : L < T) (hs : 1 ≤ s)
    (a : ℝ) {g : ℤ → ℂ} (hg : shapeData T (s+1) g)
    {u du : ℤ → ℝ → ℂ} (hu : stripB T (s+1) u) (h0 : ∀ n, u n 0 = 0)
    (hu' : ∀ n x, x ∈ Ioo 0 T → HasDerivAt (u n) (du n x) x)
    (hdu : ∀ n x, x ∈ Ioo 0 T → HasDerivAt (du n)
      (stripFreq n ^ 2 • u n x - stripAngularProduct (stripPotential a g) u n x) x) :
    HasSum (fun n => (conj (u n L) * du n L).im) 0 :=
  flux_zero hL hLT hs (stripPotential_bound (hL.trans hLT) hs a hg).1
    (fun n x _ => potential_real a g n x) hu h0 hu' hdu

/-- A projected zero leaves only the physical mode 1.  Its contribution to
the current forces even this residual to vanish. -/
theorem projected_zero (hL : 0 < L) (s : ℕ) {d : ℝ} (hd : d ≠ 0)
    (U : StripPacked (2*L)) {u du : ℤ → ℝ → ℂ}
    (he : ∀ n, StripPacked.raw s U n L = u n L)
    (hzero : traceMap hL s d U = 0)
    (hproj : (du 1 L).re ≠ 0)
    (hflux : HasSum (fun n => (conj (u n L) * du n L).im) 0) :
    (∀ j, u j L = 0) ∧ (∀ j, StripPacked.raw s U j L = 0) ∧
      (∀ θ, middleValue L s U θ = 0) := by
  obtain ⟨c, hc⟩ := (traceMap_kernel hL s hd U).mp hzero
  have hi := hflux.tsum_eq
  rw [tsum_eq_single (1 : ℤ)] at hi
  · rw [← he, hc, if_pos rfl] at hi
    have hmul : -(d*c) * (du 1 L).re = 0 := by
      simpa [Complex.mul_im, Complex.mul_re] using hi
    have hc₀ := (mul_eq_zero.mp (neg_eq_zero.mp
      ((mul_eq_zero.mp hmul).resolve_right hproj))).resolve_left hd
    have hu := middleValue_one_mode s U hc
    exact ⟨fun j => by rw [← he]; simp [hc, hc₀],
      fun j => by simp [hc j, hc₀], fun θ => by simp [hu θ, hc₀]⟩
  · intro j hj
    simp [← he j, hc j, hj]

/-- Physical mode matching and the open-cylinder equations suffice to recover
the entire zero trace, with no independent flux or endpoint-energy condition. -/
theorem recover_zero (hL : 0 < L) (hs : 1 ≤ s) {d : ℝ} (hd : d ≠ 0)
    (a : ℝ) {g : ℤ → ℂ} (hg : shapeData (2*L) (s+1) g)
    (U : StripPacked (2*L)) {u du : ℤ → ℝ → ℂ}
    (hu : stripB (2*L) (s+1) u) (h0 : ∀ n, u n 0 = 0)
    (hu' : ∀ n x, x ∈ Ioo 0 (2*L) → HasDerivAt (u n) (du n x) x)
    (hdu : ∀ n x, x ∈ Ioo 0 (2*L) → HasDerivAt (du n)
      (stripFreq n ^ 2 • u n x - stripAngularProduct (stripPotential a g) u n x) x)
    (he : ∀ n, EqOn (StripPacked.raw (s+1) U n) (u n) (Icc 0 (2*L)))
    (hzero : traceMap hL (s+1) d U = 0)
    (hproj : (du 1 L).re ≠ 0) :
    (∀ j, u j L = 0) ∧ (∀ j, StripPacked.raw (s+1) U j L = 0) ∧
      (∀ θ, middleValue L (s+1) U θ = 0) :=
  projected_zero hL (s+1) hd U (fun n => he n ⟨hL.le, by linarith⟩)
    hzero hproj (shape_flux_zero hL (by linarith : L < 2*L) hs a hg hu h0 hu' hdu)

end FPW.WallFlux
