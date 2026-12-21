import FPW.WallFlux
import FPW.WarpCylinder

/-!
# The projected equation for a real cylinder

The input shape uses the paired frequency convention of ModeBanach.  The
coefficient and solution orders are s and s+1 respectively.  Physical data
need only a uniform bound, continuity, the given traces, and interior ODEs.
-/

noncomputable section

namespace FPW.WallSolution

open Set Filter Topology MeasureTheory
open scoped ComplexConjugate NNReal
open ModeBanach ModeBlock WarpCylinder WallProjection

variable {L : ℝ} {s : ℕ} {V : Type*}

/-- Embed both signed Laurent tails, with real constant, in the endpoint
coordinates used by the conformal strip potential. -/
def shapeMap (hL : 0 ≤ L) (q : ℕ) : Space →L[ℝ] StripEndpoint := by
  let A : Space →ₗ[ℝ] StripEndpoint :=
    { toFun := fun g => StripPacked.packShape (coeff_shapeData hL q g)
      map_add' := by
        intro u v
        apply lp.ext
        funext n
        change shapeWeight (2*L) q n • coeff L q (u + v) n =
          shapeWeight (2*L) q n • coeff L q u n + shapeWeight (2*L) q n • coeff L q v n
        rw [coeff_add, Pi.add_apply, smul_add]
      map_smul' := by
        intro r u
        apply lp.ext
        funext n
        change shapeWeight (2*L) q n • coeff L q (r • u) n =
          r • shapeWeight (2*L) q n • coeff L q u n
        rw [coeff_smul, Pi.smul_apply, smul_comm] }
  apply A.mkContinuous 3
  intro u
  change ‖StripPacked.packShape (coeff_shapeData hL q u)‖ ≤ _
  rw [StripPacked.packShape_norm]
  exact coeff_shapeSize hL q u

theorem shapeMap_coeff (hL : 0 ≤ L) (q : ℕ) (g : Space) :
    StripPacked.shapeCoeff (2*L) q (shapeMap hL q g) = coeff L q g :=
  StripPacked.shapeCoeff_packShape (coeff_shapeData hL q g)

theorem shapeMap_bound (hL : 0 ≤ L) (q : ℕ) (g : Space) :
    ‖shapeMap hL q g‖ ≤ 3 * ‖g‖ :=
  (StripPacked.packShape_norm (coeff_shapeData hL q g)).trans_le (coeff_shapeSize hL q g)

theorem length_pos (hL : 0 < L) : 0 < 2*L := by linarith

/-- The actual potential, in the coordinates of the Green operator. -/
def potential (hL : 0 < L) (hs : 1 ≤ s) (a : ℝ) (g : Space) : StripPacked (2*L) :=
  StripPacked.potential (length_pos hL) hs a (shapeMap hL.le (s+1) g)

theorem raw_potential (hL : 0 < L) (hs : 1 ≤ s) (a : ℝ) (g : Space) (n : ℤ)
    {x : ℝ} (hx : x ∈ Icc 0 (2*L)) :
    StripPacked.raw s (potential hL hs a g) n x =
      stripPotential a (coeff L (s+1) g) n x := by
  rw [potential, StripPacked.raw_potential _ _ _ _ _ hx, shapeMap_coeff]

theorem potential_analyticAt (hL : 0 < L) (hs : 1 ≤ s) (a : ℝ) (g : Space) :
    AnalyticAt ℝ (potential hL hs a) g :=
  (StripPacked.potential_analyticAt (length_pos hL) hs a _).comp
    ((shapeMap hL.le (s+1)).analyticAt g)

def Admissible (hL : 0 < L) (hs : 1 ≤ s) (K : ℕ) (a : ℝ) (g : Space) : Prop :=
  StripPacked.Admissible (length_pos hL) hs K (potential hL hs a g)

/-- The cutoff is uniform in the incident data and the shape in a fixed ball. -/
theorem neighborhood (hL : 0 < L) (hs : 1 ≤ s) (a : ℝ) :
    ∃ (K : ℕ) (r : ℝ), 0 < r ∧ ∀ g : Space, ‖g‖ < r → Admissible hL hs K a g := by
  obtain ⟨K, r, hr, hb⟩ := StripPacked.potential_neighborhood (length_pos hL) hs a
  refine ⟨K, r / 3, by positivity, fun g hg => hb (shapeMap hL.le (s+1) g) ?_⟩
  exact (shapeMap_bound hL.le (s+1) g).trans_lt (by linarith)

/-- Reconstructed field, with a prescribed finite low band and outer trace. -/
def field (hL : 0 < L) (hs : 1 ≤ s) (K : ℕ) (a : ℝ)
    (low : Space × V → StripPacked (2*L)) (z : Space × V → StripEndpoint)
    (p : Space × V) : StripPacked (2*L) :=
  StripPacked.shapeSolution (length_pos hL) hs K a
    (shapeMap hL.le (s+1) p.1) (low p) (z p)

def projected (hL : 0 < L) (hs : 1 ≤ s) (K : ℕ) (a d : ℝ)
    (low : Space × V → StripPacked (2*L)) (z : Space × V → StripEndpoint) :
    Space × V → Space :=
  equation hL (s+1) d (field hL hs K a low z)

theorem field_analyticAt [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hL : 0 < L) (hs : 1 ≤ s) (K : ℕ) (a : ℝ)
    {low : Space × V → StripPacked (2*L)} {z : Space × V → StripEndpoint} {p : Space × V}
    (hl : AnalyticAt ℝ low p) (hz : AnalyticAt ℝ z p) (ha : Admissible hL hs K a p.1) :
    AnalyticAt ℝ (field hL hs K a low z) p :=
  StripPacked.shapeSolution_analyticAt (length_pos hL) hs K a
    (((shapeMap hL.le (s+1)).analyticAt p.1).comp
      ((ContinuousLinearMap.fst ℝ Space V).analyticAt p)) hl hz ha

theorem projected_analyticAt [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hL : 0 < L) (hs : 1 ≤ s) (K : ℕ) (a d : ℝ)
    {low : Space × V → StripPacked (2*L)} {z : Space × V → StripEndpoint} {p : Space × V}
    (hl : AnalyticAt ℝ low p) (hz : AnalyticAt ℝ z p) (ha : Admissible hL hs K a p.1) :
    AnalyticAt ℝ (projected hL hs K a d low z) p :=
  equation_analyticAt hL (s+1) d (field_analyticAt hL hs K a hl hz ha)

/-- The hypotheses on the physical field contain neither a derivative norm
nor an independent flux identity. -/
structure Physical (L a : ℝ) (q : ℕ) (g : Space) (u du : ℤ → ℝ → ℂ) : Prop where
  cont : ∀ n, ContinuousOn (u n) (Icc 0 (2*L))
  bounded : ∃ M : ℝ, ∀ n, ∀ x ∈ Icc 0 (2*L), ‖u n x‖ ≤ M
  inner_zero : ∀ n, u n 0 = 0
  deriv : ∀ n x, x ∈ Ioo 0 (2*L) → HasDerivAt (u n) (du n x) x
  equation : ∀ n x, x ∈ Ioo 0 (2*L) → HasDerivAt (du n)
    (stripFreq n ^ 2 • u n x -
      stripAngularProduct (stripPotential a (coeff L q g)) u n x) x

/-- Only the low columns and the outer endpoint are supplied directly to the
weighted inverse. -/
structure Observations (L : ℝ) (q K : ℕ) (low : StripPacked (2*L)) (z : StripEndpoint)
    (u : ℤ → ℝ → ℂ) : Prop where
  lower : ∀ n, EqOn (StripPacked.raw q low n) (stripLower K u n) (Icc 0 (2*L))
  outer : StripPacked.endpoint q z = fun j => u j (2*L)

/-- Recover the strip exactly with ordinary boundedness at the starting point. -/
theorem field_recover (hL : 0 < L) (hs : 1 ≤ s) (K : ℕ) (a : ℝ)
    {low : Space × V → StripPacked (2*L)} {z : Space × V → StripEndpoint} {p : Space × V}
    {u du : ℤ → ℝ → ℂ} (ha : Admissible hL hs K a p.1)
    (hu : Physical L a (s+1) p.1 u du)
    (ho : Observations L (s+1) K (low p) (z p) u) :
    stripB (2*L) (s+1) u ∧
      ∀ n, EqOn (StripPacked.raw (s+1) (field hL hs K a low z p) n) (u n) (Icc 0 (2*L)) := by
  have hz := StripPacked.endpoint_summable (s+1) (z p)
  rw [ho.outer] at hz
  obtain ⟨M, hM⟩ := hu.bounded
  have hc := (stripPotential_bound (length_pos hL) hs a (coeff_shapeData hL.le (s+1) p.1)).1
  have hsq := StripPacked.bounded_to_uniformSq (length_pos hL) hs K (s+1) hc hu.cont hM hz
    hu.inner_zero (fun n _ => hu.deriv n) (fun n _ => hu.equation n)
  refine StripPacked.shapeSolution_recover (length_pos hL) hs K a
    (shapeMap hL.le (s+1) p.1) (low p) (z p) ha hsq ho.lower ho.outer hu.inner_zero
      (fun n _ => hu.deriv n) ?_
  rw [shapeMap_coeff]
  exact fun n _ => hu.equation n

theorem projected_recover (hL : 0 < L) (hs : 1 ≤ s) (K : ℕ) (a : ℝ)
    {d : ℝ} (hd : d ≠ 0)
    {low : Space × V → StripPacked (2*L)} {z : Space × V → StripEndpoint} {p : Space × V}
    {u du : ℤ → ℝ → ℂ} (ha : Admissible hL hs K a p.1)
    (hu : Physical L a (s+1) p.1 u du)
    (ho : Observations L (s+1) K (low p) (z p) u)
    (hzero : projected hL hs K a d low z p = 0) (hproj : (du 1 L).re ≠ 0) :
    (∀ j, u j L = 0) ∧ (∀ j, StripPacked.raw (s+1) (field hL hs K a low z p) j L = 0) ∧
      (∀ θ, middleValue L (s+1) (field hL hs K a low z p) θ = 0) := by
  obtain ⟨hb, he⟩ := field_recover hL hs K a ha hu ho
  exact WallFlux.recover_zero hL hs hd a (coeff_shapeData hL.le (s+1) p.1)
    (field hL hs K a low z p) hb hu.inner_zero hu.deriv hu.equation he hzero hproj

private theorem half_subset (hL : 0 < L) : Icc 0 L ⊆ Icc 0 (2*L) :=
  Icc_subset_Icc_right (by linarith)

private theorem raw_bound (hL : 0 < L) (q : ℕ) (U : StripPacked (2*L)) (n : ℤ)
    {x : ℝ} (hx : x ∈ Icc 0 (2*L)) :
    ‖StripPacked.raw q U n x‖ ≤ ‖U‖ := by
  refine (stripAbs_point (StripPacked.raw_mem (length_pos hL) q U) hx n).trans ?_
  refine le_trans ?_ (lp.norm_apply_le_norm (by norm_num) U n)
  rw [← StripPacked.raw_column (length_pos hL)]
  exact le_mul_of_one_le_left
    (stripModeSup_nonneg (length_pos hL) _ (StripPacked.raw_continuous q U n))
    (one_le_pow₀ (stripBracket_one_le n))

private theorem moment_cont (hL : 0 < L) (q : ℕ) (n : ℤ) (U : StripPacked (2*L)) :
    ContinuousOn (fun x => x • StripPacked.raw q U n x) (Icc 0 L) :=
  continuousOn_id.smul ((StripPacked.raw_continuous q U n).mono (half_subset hL))

/-- First moment of a signed mode on the inner half of the real cylinder. -/
def moment (hL : 0 < L) (q : ℕ) (n : ℤ) : StripPacked (2*L) →L[ℝ] ℂ := by
  let A : StripPacked (2*L) →ₗ[ℝ] ℂ :=
    { toFun := fun U => ∫ x in (0 : ℝ)..L, x • StripPacked.raw q U n x
      map_add' := by
        intro U W
        simp only [StripPacked.raw_add, smul_add]
        exact intervalIntegral.integral_add
          ((moment_cont hL q n U).intervalIntegrable_of_Icc hL.le)
          ((moment_cont hL q n W).intervalIntegrable_of_Icc hL.le)
      map_smul' := by
        intro c U
        simp only [RingHom.id_apply, StripPacked.raw_real_smul]
        rw [← intervalIntegral.integral_smul]
        exact intervalIntegral.integral_congr (fun x _ => smul_comm x c _) }
  apply A.mkContinuous (L^2)
  intro U
  change ‖∫ x in (0 : ℝ)..L, x • StripPacked.raw q U n x‖ ≤ _
  have hb : ∀ x ∈ uIoc 0 L, ‖x • StripPacked.raw q U n x‖ ≤ L * ‖U‖ := by
    intro x hx
    rw [uIoc_of_le hL.le] at hx
    rw [norm_smul, Real.norm_of_nonneg hx.1.le]
    exact mul_le_mul hx.2 (raw_bound hL q U n (half_subset hL (Ioc_subset_Icc_self hx)))
      (norm_nonneg _) hL.le
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans_eq ?_
  rw [sub_zero, abs_of_pos hL]
  ring

theorem moment_apply (hL : 0 < L) (q : ℕ) (n : ℤ) (U : StripPacked (2*L)) :
    moment hL q n U = ∫ x in (0 : ℝ)..L, x • StripPacked.raw q U n x := rfl

/-- Integration of (x v - u)' recovers the radial derivative v(L) with
no derivative data at the inner trace. -/
theorem velocity_identity (hL : 0 < L) {u v f : ℝ → ℂ}
    (hu : ContinuousOn u (Icc 0 (2*L))) (hf : ContinuousOn f (Icc 0 (2*L)))
    (h0 : u 0 = 0) (hu' : ∀ x ∈ Ioo 0 (2*L), HasDerivAt u (v x) x)
    (hv' : ∀ x ∈ Ioo 0 (2*L), HasDerivAt v (f x) x) :
    L⁻¹ • (u L + ∫ x in (0 : ℝ)..L, x • f x) = v L := by
  obtain ⟨z, hz, he⟩ := StripPacked.extend_mode_derivative (length_pos hL) hf hv'
  have hc : ContinuousOn (fun x => x • z x - u x) (Icc 0 L) :=
    ((continuousOn_id.smul hz).sub hu).mono (half_subset hL)
  have hd (x : ℝ) (hx : x ∈ Ioo 0 L) :
      HasDerivAt (fun t => t • z t - u t) (x • f x) x := by
    have hx' : x ∈ Ioo 0 (2*L) := ⟨hx.1, by linarith [hx.2]⟩
    have h := ((hasDerivAt_id' x).fun_smul (hv' x hx')).fun_sub (hu' x hx')
    rw [one_smul, add_sub_cancel_right] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hx'] with t ht
    rw [he ht]
  have hcont : ContinuousOn (fun x => x • f x) (Icc 0 L) :=
    continuousOn_id.smul (hf.mono (half_subset hL))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL.le hc hd
    (hcont.intervalIntegrable_of_Icc hL.le), he (show L ∈ Ioo 0 (2*L) from ⟨hL, by linarith⟩),
    h0, zero_smul, sub_zero, sub_zero, add_sub_cancel, inv_smul_smul₀ hL.ne']

/-- Source columns for the mode equation of a fixed n. Only column n is
read from this packed family. -/
def acceleration (hL : 0 < L) (hs : 1 ≤ s) (a : ℝ) (n : ℤ)
    (g : Space) (U : StripPacked (2*L)) : StripPacked (2*L) :=
  let W := StripPacked.lowerOrder (length_pos hL) s U
  stripFreq n ^ 2 • W - StripPacked.mulReal (length_pos hL) hs (potential hL hs a g) W

theorem acceleration_read (hL : 0 < L) (hs : 1 ≤ s) (a : ℝ) (n : ℤ)
    (g : Space) (U : StripPacked (2*L)) {u : ℤ → ℝ → ℂ}
    (he : ∀ j, EqOn (StripPacked.raw (s+1) U j) (u j) (Icc 0 (2*L)))
    {x : ℝ} (hx : x ∈ Icc 0 (2*L)) :
    StripPacked.raw s (acceleration hL hs a n g U) n x =
      stripFreq n ^ 2 • u n x - stripAngularProduct (stripPotential a (coeff L (s+1) g)) u n x := by
  have hsub (W Z : StripPacked (2*L)) :
      StripPacked.raw s (W-Z) n x = StripPacked.raw s W n x - StripPacked.raw s Z n x := by
    rw [StripPacked.raw_at _ _ _ hx, StripPacked.raw_at _ _ _ hx, StripPacked.raw_at _ _ _ hx]
    exact smul_sub _ _ _
  let W := StripPacked.lowerOrder (length_pos hL) s U
  change StripPacked.raw s (stripFreq n ^ 2 • W -
    StripPacked.product (length_pos hL) hs (potential hL hs a g) W) n x = _
  rw [hsub, StripPacked.raw_real_smul, StripPacked.raw_product _ _ _ _ _ hx]
  simp only [W, StripPacked.raw_lowerOrder (length_pos hL) s U _ hx,
    he _ hx, raw_potential hL hs a g _ hx, stripAngularProduct]

/-- A real-analytic expression for each velocity on the middle circle. -/
def velocity (hL : 0 < L) (hs : 1 ≤ s) (a : ℝ) (n : ℤ)
    (g : Space) (U : StripPacked (2*L)) : ℂ :=
  L⁻¹ • (middle hL (s+1) n U + moment hL s n (acceleration hL hs a n g U))

theorem velocity_analyticAt [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hL : 0 < L) (hs : 1 ≤ s) (a : ℝ) (n : ℤ)
    {U : Space × V → StripPacked (2*L)} {p : Space × V} (hU : AnalyticAt ℝ U p) :
    AnalyticAt ℝ (fun q => velocity hL hs a n q.1 (U q)) p := by
  have hg := (potential_analyticAt hL hs a p.1).comp ((ContinuousLinearMap.fst ℝ Space V).analyticAt p)
  have hw := (((StripPacked.lowerOrder (length_pos hL) s).restrictScalars ℝ).analyticAt _).comp hU
  have hm := ((StripPacked.mulReal (length_pos hL) hs).analyticAt_bilinear _).comp₂ hg hw
  have hf : AnalyticAt ℝ (fun q => acceleration hL hs a n q.1 (U q)) p :=
    (hw.const_smul (c := stripFreq n ^ 2)).sub hm
  exact ((((middle hL (s+1) n).analyticAt _).comp hU).add
    (((moment hL s n).analyticAt _).comp hf)).const_smul (c := L⁻¹)

theorem velocity_eq (hL : 0 < L) (hs : 1 ≤ s) (a : ℝ) (n : ℤ)
    {g : Space} {U : StripPacked (2*L)} {u du : ℤ → ℝ → ℂ}
    (hu : Physical L a (s+1) g u du)
    (he : ∀ j, EqOn (StripPacked.raw (s+1) U j) (u j) (Icc 0 (2*L))) :
    velocity hL hs a n g U = du n L := by
  rw [velocity, middle_apply, he n (show L ∈ Icc 0 (2*L) from ⟨hL.le, by linarith⟩), moment_apply]
  refine velocity_identity hL (hu.cont n) (StripPacked.raw_continuous s _ n)
    (hu.inner_zero n) (hu.deriv n) ?_
  intro x hx
  rw [acceleration_read hL hs a n g U he (Ioo_subset_Icc_self hx)]
  exact hu.equation n x hx

/-- Checkable agreement of any packed inverse with a physical field. -/
structure Matches (L a : ℝ) (q : ℕ) (g : Space) (U : StripPacked (2*L))
    (u du : ℤ → ℝ → ℂ) : Prop where
  physical : Physical L a q g u du
  readout : ∀ n, EqOn (StripPacked.raw q U n) (u n) (Icc 0 (2*L))

theorem Matches.mem {a : ℝ} {q : ℕ} {g : Space} {U : StripPacked (2*L)}
    {u du : ℤ → ℝ → ℂ} (h : Matches L a q g U u du) (hL : 0 < L) :
    stripB (2*L) q u := by
  have ht := length_pos hL
  refine (stripB_bound (t := q) ht zero_le_one (StripPacked.raw_mem ht q U) h.physical.cont ?_).1
  intro n
  rw [one_mul]
  unfold stripColumn
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (stripBracket_nonneg n) q)
  apply stripModeSup_le ht
  intro x hx
  rw [← h.readout n hx]
  exact le_stripModeSup _ (StripPacked.raw_continuous q U n) hx

theorem Matches.trace_iff {a d : ℝ} {g : Space} {U : StripPacked (2*L)}
    {u du : ℤ → ℝ → ℂ} (h : Matches L a (s+1) g U u du)
    (hL : 0 < L) (hs : 1 ≤ s) (hd : d ≠ 0) (hproj : (du 1 L).re ≠ 0) :
    traceMap hL (s+1) d U = 0 ↔ ∀ n, u n L = 0 := by
  constructor
  · intro hz
    exact (WallFlux.recover_zero hL hs hd a (coeff_shapeData hL.le (s+1) g) U
      (h.mem hL) h.physical.inner_zero h.physical.deriv h.physical.equation
      h.readout hz hproj).1
  · intro hz
    apply (traceMap_zero_iff hL (s+1) d U).mpr
    refine ⟨0, fun j => ?_⟩
    have hx : L ∈ Icc 0 (2*L) := ⟨hL.le, by linarith⟩
    simp [residual_apply, h.readout _ hx, hz]

/-- Directional tests are now stated solely on the physical signed modes. -/
structure PhysicalDirections (L b C d : ℝ) (R : ℕ → ℂ) (q : ℕ)
    (u : Space × V → ℤ → ℝ → ℂ) (v₀ : V) : Prop where
  mean : ∀ x : Space, HasDerivAt
    (fun t : ℝ => u (t • x, v₀) 1 L / (d : ℂ)) (meanRaw b C R x.1) 0
  modes : ∀ (x : Space) (n : ℕ), HasDerivAt
    (fun t : ℝ => (u (t • x, v₀) ((n : ℤ)+2) L / (d : ℂ),
      u (t • x, v₀) (-(n : ℤ)) L / (d : ℂ)))
    (formulaFive b C R n (displacements (scale L (n+1)) (input L (weight q) n x))) 0

section Family

variable [NormedAddCommGroup V] [NormedSpace ℝ V]
  {a b C d : ℝ} {R : ℕ → ℂ} {v₀ : V}
  {U : Space × V → StripPacked (2*L)} {u du : Space × V → ℤ → ℝ → ℂ}

omit [NormedSpace ℝ V] in
theorem physical_directions {q : ℕ} (hL : 0 < L)
    (hm : ∀ᶠ p in 𝓝 ((0 : Space), v₀), Matches L a q p.1 (U p) (u p) (du p))
    (hd : PhysicalDirections L b C d R q u v₀) :
    MiddleDirections L b C d R q U v₀ := by
  have he (x : Space) : ∀ᶠ t : ℝ in 𝓝 0, ∀ n,
      StripPacked.raw q (U (t • x, v₀)) n L = u (t • x, v₀) n L := by
    have ht : Tendsto (fun t : ℝ => (t • x, v₀)) (𝓝 0) (𝓝 (0, v₀)) := by
      simpa using (show Continuous (fun t : ℝ => (t • x, v₀)) by fun_prop).tendsto 0
    exact (ht.eventually hm).mono (fun _ h n => h.readout n ⟨hL.le, by linarith⟩)
  constructor
  · intro x
    apply (hd.mean x).congr_of_eventuallyEq
    filter_upwards [he x] with t ht
    rw [ht]
  · intro x n
    apply (hd.modes x n).congr_of_eventuallyEq
    filter_upwards [he x] with t ht
    rw [ht, ht]

/-- Shrink the two balls, retaining the half-radius bound, so any local
condition holds on the full product of the balls and not just the branch. -/
theorem shrink_implicit {F : Space × V → Space} {G : V → Space} {r δ : ℝ} {K : ℝ≥0}
    {P : Space × V → Prop} (hG : IsImplicitWall F v₀ G r δ K)
    (hP : ∀ᶠ p in 𝓝 ((0 : Space), v₀), P p) :
    ∃ r' δ', IsImplicitWall F v₀ G r' δ' K ∧ r' ≤ r ∧ δ' ≤ δ ∧
      ∀ v ∈ Metric.ball v₀ δ', ∀ g : Space, ‖g‖ < r' → P (g,v) := by
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp hP
  let ρ := min r ε
  have hρ : 0 < ρ := lt_min hG.shape_pos hε
  have hG₀ := (hG.analytic v₀ (Metric.mem_ball_self hG.input_pos)).continuousAt
  have hsmall : ∀ᶠ v in 𝓝 v₀, ‖G v‖ < ρ / 2 :=
    hG₀.norm.eventually (gt_mem_nhds (by change ‖G v₀‖ < ρ / 2; rw [hG.at_base, norm_zero]; positivity))
  obtain ⟨η, hη, hg⟩ := Metric.eventually_nhds_iff.mp hsmall
  let τ := min δ (min ε η)
  have hτ : 0 < τ := lt_min hG.input_pos (lt_min hε hη)
  have hδ : τ ≤ δ := min_le_left _ _
  have hsub : Metric.ball v₀ τ ⊆ Metric.ball v₀ δ := Metric.ball_subset_ball hδ
  refine ⟨ρ, τ, ⟨hρ, hτ, hG.at_base, hG.analytic.mono hsub, hG.lipschitz.mono hsub,
    fun v hv => hg ((Metric.mem_ball.mp hv).trans_le (min_le_of_right_le (min_le_right _ _))),
    fun v hv => hG.projected_zero v (hsub hv),
    fun v hv g hh => hG.unique v (hsub hv) g (hh.trans_le (min_le_left _ _))⟩,
    min_le_left _ _, hδ, ?_⟩
  intro v hv g h
  apply he
  rw [Prod.dist_eq, dist_zero_right]
  exact max_lt_iff.mpr ⟨h.trans_le (min_le_right _ _),
    (Metric.mem_ball.mp hv).trans_le (min_le_of_right_le (min_le_left _ _))⟩

/-- Nondegeneracy follows from its base value even if no continuity of the
family of velocities has been supplied. -/
theorem velocity_near (hL : 0 < L) (hs : 1 ≤ s) (hU : AnalyticAt ℝ U (0,v₀))
    (hm : ∀ᶠ p in 𝓝 ((0 : Space), v₀), Matches L a (s+1) p.1 (U p) (u p) (du p))
    (hne : (du (0,v₀) 1 L).re ≠ 0) :
    ∀ᶠ p in 𝓝 ((0 : Space), v₀), (du p 1 L).re ≠ 0 := by
  let F := fun p : Space × V => (velocity hL hs a 1 p.1 (U p)).re
  have hF : AnalyticAt ℝ F (0,v₀) :=
    (Complex.reCLM.analyticAt _).comp (velocity_analyticAt hL hs a 1 hU)
  have hbase : F (0,v₀) ≠ 0 := by
    unfold F
    rw [velocity_eq hL hs a 1 hm.self_of_nhds.physical hm.self_of_nhds.readout]
    exact hne
  filter_upwards [hm, hF.continuousAt.eventually_ne hbase] with p hp hfp
  unfold F at hfp
  rw [velocity_eq hL hs a 1 hp.physical hp.readout] at hfp
  exact hfp

/-- On an entire product of open balls, the physical mode equations detect
exactly the selected shape.  The implicit shape is constructed, not supplied. -/
structure Solved (hL : 0 < L) (a d : ℝ) (q : ℕ) (v₀ : V)
    (U : Space × V → StripPacked (2*L)) (u du : Space × V → ℤ → ℝ → ℂ)
    (G : V → Space) (r δ : ℝ) (K : ℝ≥0) : Prop where
  branch : IsImplicitWall (equation hL q d U) v₀ G r δ K
  comparison : ∀ v ∈ Metric.ball v₀ δ, ∀ g : Space, ‖g‖ < r →
    Matches L a q g (U (g,v)) (u (g,v)) (du (g,v)) ∧
    (du (g,v) 1 L).re ≠ 0 ∧ ((∀ j, u (g,v) j L = 0) ↔ G v = g)
  zero : ∀ v ∈ Metric.ball v₀ δ, (∀ j, u (G v,v) j L = 0) ∧
    (∀ j, StripPacked.raw q (U (G v,v)) j L = 0) ∧
    (∀ θ, middleValue L q (U (G v,v)) θ = 0)

set_option maxHeartbeats 600000 in
theorem implicit_of_packed [CompleteSpace V] (h : Transfer L b C R) (hs : 1 ≤ s)
    (hd : d ≠ 0) (hU : AnalyticAt ℝ U (0,v₀))
    (hm : ∀ᶠ p in 𝓝 ((0 : Space), v₀), Matches L a (s+1) p.1 (U p) (u p) (du p))
    (hz : ∀ j, u (0,v₀) j L = 0) (hne : (du (0,v₀) 1 L).re ≠ 0)
    (hdir : MiddleDirections L b C d R (s+1) U v₀) :
    ∃ (G : V → Space) (r δ : ℝ) (K : ℝ≥0), Solved h.gap a d (s+1) v₀ U u du G r δ K := by
  have hx : L ∈ Icc 0 (2*L) := ⟨h.gap.le, by linarith [h.gap]⟩
  have hzero (j : ℤ) : StripPacked.raw (s+1) (U (0,v₀)) j L = 0 :=
    (hm.self_of_nhds.readout j hx).trans (hz j)
  obtain ⟨G, r, δ, K, hG⟩ := implicitWall_of_modes h (weight_pos (s+1))
    (equation_analyticAt h.gap (s+1) d hU) (equation_zero h.gap (s+1) d hzero)
    (equation_directions h hdir)
  obtain ⟨ρ, τ, hnew, _, _, hh⟩ := shrink_implicit hG
    (hm.and (velocity_near h.gap hs hU hm hne))
  refine ⟨G, ρ, τ, K, hnew, ?_, ?_⟩
  · intro v hv g hg
    obtain ⟨hp, hn⟩ := hh v hv g hg
    refine ⟨hp, hn, ?_, ?_⟩
    · intro hz'
      exact hnew.unique v hv g hg ((hp.trace_iff h.gap hs hd hn).mpr hz')
    · intro he
      subst g
      exact (hp.trace_iff h.gap hs hd hn).mp (hnew.projected_zero v hv)
  · intro v hv
    have hg : ‖G v‖ < ρ := (hnew.small v hv).trans (by linarith [hnew.shape_pos])
    obtain ⟨hp, hn⟩ := hh v hv (G v) hg
    exact WallFlux.recover_zero h.gap hs hd a (coeff_shapeData h.gap.le (s+1) (G v))
      (U (G v,v)) (hp.mem h.gap) hp.physical.inner_zero hp.physical.deriv hp.physical.equation
      hp.readout (hnew.projected_zero v hv) hn

/-- The same conclusion starting from directional identities for the physical
coefficients, without taking a derivative in the weighted target. -/
theorem implicit_of_physical [CompleteSpace V] (h : Transfer L b C R) (hs : 1 ≤ s)
    (hd : d ≠ 0) (hU : AnalyticAt ℝ U (0,v₀))
    (hm : ∀ᶠ p in 𝓝 ((0 : Space), v₀), Matches L a (s+1) p.1 (U p) (u p) (du p))
    (hz : ∀ j, u (0,v₀) j L = 0) (hne : (du (0,v₀) 1 L).re ≠ 0)
    (hdir : PhysicalDirections L b C d R (s+1) u v₀) :
    ∃ (G : V → Space) (r δ : ℝ) (K : ℝ≥0), Solved h.gap a d (s+1) v₀ U u du G r δ K :=
  implicit_of_packed h hs hd hU hm hz hne (physical_directions h.gap hm hdir)

/-- In the Green reconstruction, inequality bounds on the physical
coefficients and the verified low and outer traces supply all matching data.
The low and outer observation maps are the two analytic inputs. -/
theorem implicit_of_observations [CompleteSpace V] (h : Transfer L b C R)
    (hs : 1 ≤ s) (hd : d ≠ 0) (K : ℕ)
    {low : Space × V → StripPacked (2*L)} {z : Space × V → StripEndpoint}
    (hl : AnalyticAt ℝ low (0,v₀)) (hz : AnalyticAt ℝ z (0,v₀))
    (hdata : ∀ᶠ p in 𝓝 ((0 : Space), v₀), Admissible h.gap hs K a p.1 ∧
      Physical L a (s+1) p.1 (u p) (du p) ∧ Observations L (s+1) K (low p) (z p) (u p))
    (hzero : ∀ j, u (0,v₀) j L = 0) (hne : (du (0,v₀) 1 L).re ≠ 0)
    (hdir : PhysicalDirections L b C d R (s+1) u v₀) :
    ∃ (G : V → Space) (r δ : ℝ) (k : ℝ≥0),
      Solved h.gap a d (s+1) v₀ (field h.gap hs K a low z) u du G r δ k := by
  refine implicit_of_physical h hs hd (field_analyticAt h.gap hs K a hl hz
    hdata.self_of_nhds.1) ?_ hzero hne hdir
  filter_upwards [hdata] with p hp
  exact ⟨hp.2.1, (field_recover h.gap hs K a hp.1 hp.2.1 hp.2.2).2⟩

variable {q : ℕ} {hL : 0 < L} {G : V → Space} {r δ : ℝ} {K : ℝ≥0}

/-- Only covariance at the selected shape is used. The exponent is
1 - n for a rotating incident field renormalized by exp(iα). -/
theorem Solved.rotation_orbit (h : Solved hL a d q v₀ U u du G r δ K)
    {v : ℝ → V} (hv₀ : v 0 ∈ Metric.ball v₀ δ) (hv : AnalyticAt ℝ v 0)
    (hcov : ∀ᶠ α in 𝓝 (0 : ℝ), ∀ n : ℤ,
      u (rotate α (G (v 0)), v α) n L = wallPhase α ^ ((1 : ℤ) - n) * u (G (v 0),v 0) n L) :
    AnalyticAt ℝ (fun α => rotate α (G (v 0))) 0 := by
  apply ((h.branch.analytic (v 0) hv₀).comp hv).congr
  have hb : ∀ᶠ α in 𝓝 (0 : ℝ), v α ∈ Metric.ball v₀ δ :=
    hv.continuousAt (Metric.isOpen_ball.mem_nhds hv₀)
  filter_upwards [hb, hcov] with α hα hc
  have hg : ‖rotate α (G (v 0))‖ < r :=
    (rotate_norm α _).trans_lt ((h.branch.small _ hv₀).trans (half_lt_self h.branch.shape_pos))
  apply (h.comparison (v α) hα _ hg).2.2.mp
  intro n
  rw [hc, (h.zero _ hv₀).1, mul_zero]

/-- The real-analytic curves are the actual Laurent parametrizations,
including the inner endpoint where interior strip analyticity alone does
not imply analyticity in the angle. -/
theorem Solved.analytic_parametrization (h : Solved hL a d q v₀ U u du G r δ K)
    (hq : 4 ≤ q) {v : ℝ → V} (hv₀ : v 0 ∈ Metric.ball v₀ δ) (hv : AnalyticAt ℝ v 0)
    (hcov : ∀ᶠ α in 𝓝 (0 : ℝ), ∀ n : ℤ,
      u (rotate α (G (v 0)), v α) n L = wallPhase α ^ ((1 : ℤ) - n) * u (G (v 0),v 0) n L)
    {x : ℝ} (hx : x ∈ Icc 0 (2*L)) :
    AnalyticOnNhd ℝ (fun θ => P a (coeff L q (G (v 0))) (coord x θ)) univ := by
  have ho := h.rotation_orbit hv₀ hv hcov
  have he : (fun θ => P a (coeff L q (G (v 0))) (coord x θ)) =
      recoveredWall (a * Real.exp x) (ev L x q) (G (v 0)) := by
    funext θ
    rw [P_recoveredWall a _ hq (coord_mem hx θ), coord_re, coord_im]
  rw [he]
  intro θ _
  have ht := wallTrace_analyticAt (ev L x q)
    (fun α t => ev_shift hx (by omega : 3 ≤ q) α t _) ho θ
  exact ((analyticAt_const (v := ((a * Real.exp x : ℝ) : ℂ))).mul (wallPhase_analyticAt θ)).mul
    ((analyticAt_const (v := (1 : ℂ))).add ht)

/-- Any pointwise Fourier reconstruction of the physical middle trace
therefore vanishes at every angle. -/
theorem Solved.pointwise_zero (h : Solved hL a d q v₀ U u du G r δ K)
    {v : V} (hv : v ∈ Metric.ball v₀ δ) {Z : ℝ → ℂ}
    (hZ : ∀ θ, HasSum (fun n : ℤ => u (G v,v) n L * wallPhase θ ^ n) (Z θ)) :
    ∀ θ, Z θ = 0 := by
  intro θ
  simpa only [(h.zero v hv).1, zero_mul, tsum_zero] using (hZ θ).tsum_eq.symm

end Family

end FPW.WallSolution
