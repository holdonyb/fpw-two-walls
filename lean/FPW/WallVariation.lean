import FPW.GrafCircle
import FPW.WallSolution
import FPW.WallDiagonal

/-!
# Shape derivative of the central circular layers

The positive physical Hankel kernel is used on both source circles.
The inner Dirichlet equation therefore provides the negative incident trace.
-/

noncomputable section

namespace FPW.WallVariation

open Filter Topology Set MeasureTheory AddCircle ModeBlock ModeBanach WarpCylinder
open scoped Real ENNReal ComplexConjugate

local instance : Fact (0 < (2 : ℝ) * π) := ⟨by positivity⟩


variable {L x : ℝ} {s : ℕ}

private theorem integrableC {f : LogTheta → ℂ} (hf : Continuous f) :
    Integrable f logCircleMeasure :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Fourier analysis as a bounded map on continuous angular traces. -/
def read (j : ℤ) : C(LogTheta, ℂ) →L[ℂ] ℂ := by
  let A : C(LogTheta, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => fourierCoeff f j
      map_add' := fun f g => congrFun
        (fourierCoeff.add (integrableC f.continuous) (integrableC g.continuous)) j
      map_smul' := fun c f => fourierCoeff.const_smul f c j }
  apply A.mkContinuous 1
  intro f
  rw [one_mul]
  have h := norm_integral_le_integral_norm (μ := logCircleMeasure)
    (fun u => fourier (-j) u • f u)
  refine h.trans ?_
  refine le_trans (integral_mono
    (((integrableC f.continuous).fourier_smul (-j)).norm)
    (integrable_const ‖f‖) (fun u => ?_)) ?_
  · rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
    exact f.norm_coe_le_norm u
  · simp

theorem read_apply (j : ℤ) (f : C(LogTheta, ℂ)) : read j f = fourierCoeff f j := rfl

/-- Coefficients of the *complex* shape perturbation at slice x. -/
def amp (L x : ℝ) (s : ℕ) (g : Space) (m : ℤ) : ℂ :=
  Real.exp ((m : ℝ) * x) • coeff L s g m

def value (L x : ℝ) (s : ℕ) (g : Space) : C(LogTheta, ℂ) :=
  ∑' m : ℤ, amp L x s g m • fourier m

theorem value_summable (hx : x ∈ Icc 0 (2*L)) (hs : 4 ≤ s) (g : Space) :
    Summable (fun m : ℤ => amp L x s g m • (fourier m : C(LogTheta, ℂ))) := by
  have hL : 0 ≤ L := by linarith [hx.1, hx.2]
  have h := (mode_summable (coeff_shapeData hL s g) hs
    (show 0 ≤ 2 by decide) (coord_mem hx 0)).norm
  have hh : Summable (fun m : ℤ => ‖amp L x s g m‖) := by
    refine h.congr fun m => ?_
    simp only [mode, coord, Complex.ofReal_zero, zero_mul, add_zero, pow_zero, one_mul, amp,
      Complex.real_smul, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_intCast]
    rw [mul_comm]
  refine Summable.of_norm ?_
  refine hh.congr fun m => ?_
  rw [norm_smul, fourier_norm, mul_one]

private theorem char_real (m : ℤ) (t : ℝ) :
    fourier m (t : LogTheta) = Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I) := by
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [fourier_coe_apply]
  congr 1
  push_cast
  field_simp

theorem value_real (hx : x ∈ Icc 0 (2*L)) (hs : 4 ≤ s) (g : Space) (t : ℝ) :
    value L x s g (t : LogTheta) = ev L x s t g := by
  have h := ContinuousMap.hasSum_apply (value_summable hx hs g).hasSum (t : LogTheta)
  have he := jet_coeff g hs (coord_mem hx t)
  rw [coord_re, coord_im] at he
  rw [← he, value, ← h.tsum_eq, jet]
  refine tsum_congr fun m => ?_
  rw [ContinuousMap.smul_apply, smul_eq_mul, char_real, mode, amp, Complex.real_smul,
    Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_intCast, coord, mul_add,
    Complex.exp_add, ← mul_assoc (m : ℂ) (t : ℂ)]
  ring

theorem value_coeff (hx : x ∈ Icc 0 (2*L)) (hs : 4 ≤ s) (g : Space) (j : ℤ) :
    fourierCoeff (value L x s g) j = amp L x s g j := by
  rw [← read_apply, value, (read j).map_tsum (value_summable hx hs g), tsum_eq_single j]
  · rw [map_smul, read_apply, fourierCoeff_fourier, Pi.single_eq_same, smul_eq_mul, mul_one]
  · intro m hm
    rw [map_smul, read_apply, fourierCoeff_fourier, Pi.single_eq_of_ne hm.symm, smul_zero]


/-- The Fourier coefficients of the real normal displacement, before
multiplication by the radius. -/
def realAmp (L x : ℝ) (s : ℕ) (g : Space) (j : ℤ) : ℂ :=
  (amp L x s g j + conj (amp L x s g (-j))) / 2

theorem realAmp_neg (L x : ℝ) (s : ℕ) (g : Space) (j : ℤ) :
    realAmp L x s g (-j) = conj (realAmp L x s g j) := by
  rw [realAmp, realAmp, neg_neg, map_div₀, map_add, starRingEnd_self_apply, map_ofNat, add_comm]

theorem realAmp_zero (L x : ℝ) (s : ℕ) (g : Space) :
    realAmp L x s g 0 = g.1 := by
  simp only [realAmp, amp, coeff_zero, neg_zero, Int.cast_zero, zero_mul, Real.exp_zero,
    one_smul, Complex.conj_ofReal]
  ring

def pairDisp (L : ℝ) (s : ℕ) (g : Space) (n : ℕ) : Pair :=
  displacements (scale L (n+1)) (input L (weight s) n g)

theorem realAmp_inner (L : ℝ) (s : ℕ) (g : Space) (n : ℕ) :
    realAmp L 0 s g ((n : ℤ)+1) = (pairDisp L s g n).1 := by
  simp only [realAmp, amp, mul_zero, Real.exp_zero, one_smul, coeff_pos, coeff_neg,
    pairDisp, displacements]

theorem realAmp_middle (L : ℝ) (s : ℕ) (g : Space) (n : ℕ) :
    realAmp L L s g ((n : ℤ)+1) = (pairDisp L s g n).2 := by
  simp only [realAmp, amp, coeff_pos, coeff_neg, Int.cast_neg, neg_mul, Real.exp_neg,
    Complex.real_smul, Complex.ofReal_inv, map_mul, map_inv₀, Complex.conj_ofReal,
    pairDisp, displacements, scale, Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_one,
    Int.cast_natCast, div_eq_mul_inv]
  ring

private theorem conj_coeff (f : LogTheta → ℂ) (j : ℤ) :
    fourierCoeff (fun u => conj (f u)) j = conj (fourierCoeff f (-j)) := by
  rw [fourierCoeff, fourierCoeff, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [smul_eq_mul, neg_neg, fourier_neg, map_mul]

private theorem re_coeff (f : C(LogTheta, ℂ)) (j : ℤ) :
    fourierCoeff (fun u => ((f u).re : ℂ)) j =
      (fourierCoeff f j + conj (fourierCoeff f (-j))) / 2 := by
  have hc : Continuous (fun u => conj (f u)) := by fun_prop
  have he : (fun u => ((f u).re : ℂ)) =
      ((2 : ℂ)⁻¹ • (⇑f + fun u => conj (f u)) : LogTheta → ℂ) := by
    funext u
    rw [Complex.re_eq_add_conj, Pi.smul_apply, Pi.add_apply, smul_eq_mul, div_eq_inv_mul]
  rw [he, fourierCoeff.const_smul,
    fourierCoeff.add (integrableC f.continuous) (integrableC hc), Pi.add_apply,
    conj_coeff, smul_eq_mul, div_eq_inv_mul]

/-- Actual derivative of the incident Bessel mode on a perturbed nodal circle. -/
def incident (r L x : ℝ) (s : ℕ) (g : Space) (u : LogTheta) : ℂ :=
  ((r : ℂ) * ((deriv besselJ1 r : ℝ) : ℂ)) *
    (fourier 1 u * ((value L x s g u).re : ℂ))

theorem incident_continuous (r L x : ℝ) (s : ℕ) (g : Space) :
    Continuous (incident r L x s g) := by unfold incident; fun_prop

theorem incident_coeff (r : ℝ) (hx : x ∈ Icc 0 (2*L)) (hs : 4 ≤ s) (g : Space) (j : ℤ) :
    fourierCoeff (incident r L x s g) j =
      (r : ℂ) * ((deriv besselJ1 r : ℝ) : ℂ) * realAmp L x s g (j-1) := by
  have h (f : LogTheta → ℂ) :
      fourierCoeff (fun u => fourier 1 u * f u) j = fourierCoeff f (j-1) := by
    rw [fourierCoeff, fourierCoeff]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [smul_eq_mul, smul_eq_mul, ← mul_assoc, ← fourier_add, show -j + 1 = -(j-1) by omega]
  unfold incident
  rw [fourierCoeff.const_mul, h, re_coeff, value_coeff hx hs, value_coeff hx hs, realAmp]


private theorem line_deriv (z : ℂ) :
    HasDerivAt (fun t : ℝ => 1 + (t : ℂ) * z) z 0 := by
  simpa only [Complex.ofReal_one, one_mul] using
    (((hasDerivAt_id' (0 : ℝ)).ofReal_comp.mul_const z).const_add (1 : ℂ))

private theorem radial_deriv (z : ℂ) :
    HasDerivAt (fun t : ℝ => ‖1 + (t : ℂ) * z‖) z.re 0 := by
  have hi : inner ℝ (1 : ℂ) z = z.re := by
    have hh := norm_add_sq_real (1 : ℂ) z
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_add, one_mul, Complex.conj_re] at hh
    linarith
  have h := (line_deriv z).norm_sq.sqrt (by simp)
  simp only [Real.sqrt_sq (norm_nonneg _), Complex.ofReal_zero, zero_mul, add_zero,
    norm_one, hi, one_pow, Real.sqrt_one, mul_one] at h
  exact h.congr_deriv (by ring)

/-- The tangential component drops out at a zero of J₁, before any use of the
Dirichlet equation. Both the differentiation parameter and the radius are real. -/
theorem bessel_line {r : ℝ} (hr : 0 < r) (hz : besselJ1 r = 0)
    {w : ℂ} (hw : ‖w‖ = 1) (z : ℂ) :
    HasDerivAt (fun t : ℝ => besselV0 ((r : ℂ) * w * (1 + (t : ℂ) * z)))
      (((r : ℂ) * ((deriv besselJ1 r : ℝ) : ℂ)) * (w * (z.re : ℂ))) 0 := by
  let Z := fun t : ℝ => (r : ℂ) * w * (1 + (t : ℂ) * z)
  have hd : HasDerivAt Z ((r : ℂ) * w * z) 0 := (line_deriv z).const_mul _
  have hn : HasDerivAt (fun t => ‖Z t‖) (r * z.re) 0 := by
    simp only [Z, norm_mul (↑r * w), norm_mul (r : ℂ), Complex.norm_of_nonneg hr.le,
      hw, mul_one]
    exact (radial_deriv z).const_mul r
  have hz₀ : Z 0 = (r : ℂ) * w := by simp [Z]
  have hn₀ : ‖Z 0‖ = r := by rw [hz₀, norm_mul, Complex.norm_of_nonneg hr.le, hw, mul_one]
  have hn' : (‖Z 0‖ : ℂ) ≠ 0 := by rw [hn₀]; exact Complex.ofReal_ne_zero.mpr hr.ne'
  have hb := ((hasDerivAt_besselJ1_integral ‖Z 0‖).differentiableAt.hasDerivAt.comp 0 hn).ofReal_comp
  refine ((hb.mul hd).div hn.ofReal_comp hn').congr_deriv ?_
  simp only [Function.comp_apply, hn₀, hz, Pi.mul_apply]
  simp only [hz₀, Complex.ofReal_zero,
    zero_mul, add_zero, sub_zero]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hr.ne']

theorem bessel_recovered {r : ℝ} (hr : 0 < r) (hz : besselJ1 r = 0)
    (hx : x ∈ Icc 0 (2*L)) (hs : 4 ≤ s) (g : Space) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => besselV0 (recoveredWall r (ev L x s) (t • g) θ))
      (incident r L x s g (θ : LogTheta)) 0 := by
  simp only [recoveredWall, map_smul, Complex.real_smul, incident, value_real hx hs, char_real,
    Int.cast_one, one_mul, wallPhase]
  exact bessel_line hr hz (Complex.norm_exp_ofReal_mul_I θ) _

theorem bessel_inner {a : ℝ} (ha : 0 < a) (hza : besselJ1 a = 0)
    (hL : 0 ≤ L) (hs : 4 ≤ s) (g : Space) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => besselV0 (P a (coeff L s (t • g)) (coord 0 θ)))
      (incident a L 0 s g (θ : LogTheta)) 0 := by
  simp only [P_inner a hL _ hs]
  exact bessel_recovered ha hza ⟨le_rfl, by positivity⟩ hs g θ

theorem bessel_outer {a b : ℝ} (hb : 0 < b) (hzb : besselJ1 b = 0)
    (hL : 0 ≤ L) (he : a * Real.exp L = b) (hs : 4 ≤ s) (g : Space) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => besselV0 (P a (coeff L s (t • g)) (coord L θ)))
      (incident b L L s g (θ : LogTheta)) 0 := by
  simp only [P_outer a b hL he _ hs]
  exact bessel_recovered hb hzb ⟨hL, by linarith⟩ hs g θ


/-! ## The two physical source circles and the two nodal radii -/

abbrev a := besselJ1First
abbrev b := besselJ1Second
abbrev gap := Real.log (b / a)
abbrev d := deriv besselJ1 b
abbrev C := a * deriv besselJ1 a / d
abbrev R (m : ℕ) := Hankel.order m b / Hankel.order m a

theorem gap_pos : 0 < gap := Hankel.first_two_transfer.gap
theorem d_ne : d ≠ 0 := besselJ1_first_two.2.2.2.2.2.1

theorem gap_eq : a * Real.exp gap = b := by
  have ha : 0 < a := besselJ1_first_two.1
  have hb : 0 < b := ha.trans besselJ1_first_two.2.1
  rw [gap, Real.exp_log (div_pos hb ha)]
  field_simp

/-- The first variation after substituting the base density zero. The second
term is the same two-circle field at either observation radius. -/
def first (r x : ℝ) (s : ℕ) (g : Space) (f : LogCircleL2) (u : LogTheta) : ℂ :=
  incident r gap x s g u + WallDiagonal.layer f (diskSource 0 r u)

abbrev innerFirst := first a 0
abbrev outerFirst := first b gap

theorem first_continuous (r x : ℝ) (s : ℕ) (g : Space) (f : LogCircleL2) :
    Continuous (first r x s g f) :=
  (incident_continuous r gap x s g).add
    ((WallDiagonal.layer_continuous f).comp (diskSource_continuous 0 r))

theorem first_coeff {r : ℝ} (hr : a ≤ r) (hx : x ∈ Icc 0 (2*gap)) (hs : 4 ≤ s)
    (g : Space) (f : LogCircleL2) (j : ℤ) :
    fourierCoeff (first r x s g f) j =
      (r : ℂ) * ((deriv besselJ1 r : ℝ) : ℂ) * realAmp gap x s g (j-1) +
      (besselJ j.natAbs (WallDiagonal.sourceRadius j.natAbs) : ℂ) *
        Hankel.order j.natAbs r * fourierCoeff f j := by
  have ha := integrableC (incident_continuous r gap x s g)
  have hb := integrableC ((WallDiagonal.layer_continuous f).comp (diskSource_continuous 0 r))
  refine (congrFun (fourierCoeff.add ha hb) j).trans ?_
  rw [Pi.add_apply, incident_coeff r hx hs]
  exact congrArg (_ + ·) (WallDiagonal.layer_coeff f j hr)


/-- No cancellation of Jₙ at the source is needed. The second circle handles
the exceptional source modes, and only the nonzero outgoing radial factor is
cancelled when passing from a to b. -/
theorem outer_coeff (hs : 4 ≤ s) {g : Space} {f : LogCircleL2}
    (h0 : innerFirst s g f =ᵐ[logCircleMeasure] 0) (j : ℤ) :
    fourierCoeff (outerFirst s g f) j / (d : ℂ) =
    (b : ℂ) * realAmp gap gap s g (j-1) -
      (C : ℂ) * R j.natAbs * realAmp gap 0 s g (j-1) := by
  have hgap := gap_pos
  have hzero : fourierCoeff (first a 0 s g f) j = 0 := by
    rw [fourierCoeff_congr_ae h0]
    simp [fourierCoeff]
  rw [first_coeff le_rfl ⟨le_rfl, by positivity⟩ hs] at hzero
  unfold outerFirst
  rw [first_coeff besselJ1_first_two.2.1.le ⟨hgap.le, by linarith⟩ hs]
  have hH := Hankel.nicholsonFormula.ne_zero j.natAbs besselJ1_first_two.1
  have ht (z y : ℂ) : z * Hankel.order j.natAbs b * y =
      R j.natAbs * (z * Hankel.order j.natAbs a * y) := by
    unfold R a
    field_simp
  rw [ht, eq_neg_of_add_eq_zero_right hzero]
  change ((b : ℂ) * (d : ℂ) * _ + _ * -_) / (d : ℂ) = _
  rw [C, Complex.ofReal_div, Complex.ofReal_mul]
  field_simp [Complex.ofReal_ne_zero.mpr d_ne]
  ring

theorem outer_mean (hs : 4 ≤ s) {g : Space} {f : LogCircleL2}
    (h0 : innerFirst s g f =ᵐ[logCircleMeasure] 0) :
    fourierCoeff (outerFirst s g f) 1 / (d : ℂ) = meanRaw b C R g.1 := by
  rw [outer_coeff hs h0, sub_self, realAmp_zero, realAmp_zero, Int.natAbs_one, meanRaw]

theorem outer_pair (hs : 4 ≤ s) {g : Space} {f : LogCircleL2}
    (h0 : innerFirst s g f =ᵐ[logCircleMeasure] 0) (n : ℕ) :
    (fourierCoeff (outerFirst s g f) ((n : ℤ) + 2) / (d : ℂ),
     fourierCoeff (outerFirst s g f) (-(n : ℤ)) / (d : ℂ)) =
    formulaFive b C R n (pairDisp gap s g n) := by
  rw [outer_coeff hs h0, outer_coeff hs h0, show (n : ℤ) + 2 - 1 = n + 1 by omega,
    show -(n : ℤ) - 1 = -((n : ℤ) + 1) by omega, realAmp_neg, realAmp_neg, realAmp_inner,
    realAmp_middle, show ((n : ℤ)+2).natAbs = n + 2 by omega,
    show (-(n : ℤ)).natAbs = n by omega, formulaFive]


section Identification

variable {V : Type*} {u : Space × V → ℤ → ℝ → ℂ} {v₀ : V}

/-- It suffices to identify the two unprojected physical first variations.
The density may depend on the direction, and no division by any Jₙ is
postulated. An almost-everywhere inner boundary equality suffices. -/
def Variations (s : ℕ) (u : Space × V → ℤ → ℝ → ℂ) (v₀ : V) : Prop :=
  ∀ g : Space, ∃ f : LogCircleL2,
    innerFirst s g f =ᵐ[logCircleMeasure] 0 ∧
    ∀ j : ℤ, HasDerivAt (fun t : ℝ => u (t • g, v₀) j gap)
      (fourierCoeff (outerFirst s g f) j) 0

theorem physical_directions (hs : 4 ≤ s) (h : Variations s u v₀) :
    WallSolution.PhysicalDirections gap b C d R s u v₀ := by
  constructor
  · intro g
    obtain ⟨f, h0, h₁⟩ := h g
    exact ((h₁ 1).div_const (d : ℂ)).congr_deriv (outer_mean hs h0)
  · intro g n
    obtain ⟨f, h0, h₁⟩ := h g
    exact (((h₁ ((n : ℤ) + 2)).div_const (d : ℂ)).prodMk
      ((h₁ (-(n : ℤ))).div_const (d : ℂ))).congr_deriv (outer_pair hs h0 n)

theorem middle_directions (hs : 4 ≤ s) {U : Space × V → StripPacked (2*gap)}
    (h : Variations s (fun p j x => StripPacked.raw s (U p) j x) v₀) :
    WallProjection.MiddleDirections gap b C d R s U v₀ := by
  have hm := physical_directions hs h
  exact ⟨hm.mean, hm.modes⟩

theorem equation_directions (hs : 4 ≤ s) {U : Space × V → StripPacked (2*gap)}
    (h : Variations s (fun p j x => StripPacked.raw s (U p) j x) v₀) :
    DirectionalFormula gap b C R (weight s)
      (WallProjection.equation gap_pos s d U) v₀ :=
  WallProjection.equation_directions Hankel.first_two_transfer (middle_directions hs h)

end Identification


/-! ## Differentiating actual Fourier coefficients -/

/-- The physical nodal circle after applying the shape parameter. -/
def moving (r x : ℝ) (s : ℕ) (g : Space) (u : LogTheta) : ℂ :=
  (r : ℂ) * fourier 1 u * (1 + value gap x s g u)

theorem moving_real (r : ℝ) (hx : x ∈ Icc 0 (2*gap)) (hs : 4 ≤ s)
    (g : Space) (θ : ℝ) :
    moving r x s g (θ : LogTheta) = recoveredWall r (ev gap x s) g θ := by
  rw [moving, value_real hx hs, char_real, Int.cast_one, one_mul, recoveredWall, wallPhase]

theorem moving_inner (hs : 4 ≤ s) (g : Space) (θ : ℝ) :
    moving a 0 s g (θ : LogTheta) = P a (coeff gap s g) (coord 0 θ) := by
  have hg := gap_pos
  rw [moving_real a ⟨le_rfl, by positivity⟩ hs, P_inner a hg.le _ hs]

theorem moving_outer (hs : 4 ≤ s) (g : Space) (θ : ℝ) :
    moving b gap s g (θ : LogTheta) = P a (coeff gap s g) (coord gap θ) := by
  have hg := gap_pos
  rw [moving_real b ⟨hg.le, by linarith⟩ hs, P_outer a b hg.le gap_eq _ hs]

private theorem moving_smul (r : ℝ) (hx : x ∈ Icc 0 (2*gap)) (hs : 4 ≤ s)
    (g : Space) (t : ℝ) (u : LogTheta) :
    moving r x s (t • g) u =
      (r : ℂ) * fourier 1 u * (1 + (t : ℂ) * value gap x s g u) := by
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective u
  rw [moving, value_real hx hs, value_real hx hs, map_smul, Complex.real_smul]

def incoming (r x : ℝ) (s : ℕ) (g : Space) (u : LogTheta) : ℂ :=
  besselV0 (moving r x s g u)

theorem incoming_continuous (r x : ℝ) (s : ℕ) (g : Space) :
    Continuous (incoming r x s g) := by
  exact besselV0_contDiff.continuous.comp (show Continuous (moving r x s g) by
    unfold moving
    fun_prop)

/-- Uniform domination follows from the compact parameter-angle rectangle
and the continuous differential of the entire incident mode. -/
theorem incoming_coeff_deriv {r : ℝ} (hr : 0 < r) (hz : besselJ1 r = 0)
    (hx : x ∈ Icc 0 (2*gap)) (hs : 4 ≤ s) (g : Space) (j : ℤ) :
    HasDerivAt (fun t : ℝ => fourierCoeff (incoming r x s (t • g)) j)
      (fourierCoeff (incident r gap x s g) j) 0 := by
  let z (t : ℝ) (u : LogTheta) :=
    (r : ℂ) * fourier 1 u * (1 + (t : ℂ) * value gap x s g u)
  let v (u : LogTheta) := (r : ℂ) * fourier 1 u * value gap x s g u
  let F (t : ℝ) (u : LogTheta) := fourier (-j) u * besselV0 (z t u)
  let D (t : ℝ) (u : LogTheta) :=
    fourier (-j) u * fderiv ℝ besselV0 (z t u) (v u)
  have hF (t : ℝ) : Continuous (F t) :=
    (fourier _).continuous.mul (besselV0_contDiff.continuous.comp
      (show Continuous (z t) by unfold z; fun_prop))
  have hD : Continuous (fun p : ℝ × LogTheta => D p.1 p.2) := by
    have hcont := besselV0_contDiff.continuous_fderiv (by simp)
    unfold D z v
    fun_prop
  have hdz (t : ℝ) (u : LogTheta) : HasDerivAt (fun t => z t u) (v u) t := by
    refine ((((hasDerivAt_id' t).ofReal_comp.mul_const (value gap x s g u)).const_add
      (1 : ℂ)).const_mul ((r : ℂ) * fourier 1 u)).congr_deriv ?_
    rw [Complex.ofReal_one, one_mul]
  have hd (t : ℝ) (u : LogTheta) : HasDerivAt (fun t => F t u) (D t u) t :=
    (((besselV0_contDiff.differentiable (by simp) (z t u)).hasFDerivAt.comp_hasDerivAt t
      (hdz t u)).const_mul (fourier (-j) u))
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod (isCompact_univ (X := LogTheta))).exists_bound_of_continuousOn
    (s := Icc (-1 : ℝ) 1 ×ˢ univ) hD.continuousOn
  have hD₀ : Continuous (D 0) := hD.comp (continuous_const.prodMk continuous_id)
  have hI := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (μ := logCircleMeasure) (bound := fun _ => K)
    (Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) zero_lt_one)
    (Eventually.of_forall fun t => (hF t).aestronglyMeasurable)
    (integrableC (hF 0)) hD₀.aestronglyMeasurable
    (Eventually.of_forall fun u t ht => hK (t,u) ⟨ht, mem_univ _⟩)
    (integrable_const _) (Eventually.of_forall fun u t _ => hd t u)).2
  have he (u : LogTheta) : D 0 u = fourier (-j) u * incident r gap x s g u :=
    (hd 0 u).unique ((bessel_line hr hz
      (show ‖fourier 1 u‖ = 1 by rw [fourier_one, Circle.norm_coe]) (value gap x s g u)).const_mul _)
  simp only [fourierCoeff, smul_eq_mul, incoming, moving_smul r hx hs]
  simp only [he] at hI
  exact hI


/-- The derivative of the operator is unnecessary at a zero base density.
Continuity in operator norm suffices, even at the singular observation circle. -/
theorem zero_density_derivative {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ρ : ℝ → E} {A : ℝ → E →L[ℝ] F}
    {f : E} (h0 : ρ 0 = 0) (hd : HasDerivAt ρ f 0) (hA : ContinuousAt A 0) :
    HasDerivAt (fun t => A t (ρ t)) (A 0 f) 0 := by
  rw [hasDerivAt_iff_tendsto_slope] at hd ⊢
  have hpair : Tendsto (fun t => (A t, slope ρ 0 t)) (𝓝[≠] 0) (𝓝 (A 0, f)) :=
    (hA.tendsto.mono_left nhdsWithin_le_nhds).prodMk_nhds hd
  have happ : Continuous (fun p : (E →L[ℝ] F) × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have h := (happ.tendsto (A 0, f)).comp hpair
  refine h.congr' (Eventually.of_forall fun t => ?_)
  simp only [Function.comp_apply, slope_def_module, h0, map_zero, sub_zero, map_smul]

private theorem zero_of_coeff {f : LogTheta → ℂ} (hf : Continuous f)
    (hz : ∀ j : ℤ, fourierCoeff f j = 0) : f =ᵐ[logCircleMeasure] 0 := by
  have h : MemLp f 2 logCircleMeasure :=
    hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : h.toLp f = (0 : LogCircleL2) := by
    apply (@fourierBasis (2 * π) _).repr.injective
    rw [map_zero]
    apply lp.ext
    funext n
    rw [fourierBasis_repr, fourierCoeff_congr_ae h.coeFn_toLp, hz]
    rfl
  have ha := h.coeFn_toLp.symm
  rw [he] at ha
  exact ha.trans (Lp.coeFn_zero ℂ 2 logCircleMeasure)

abbrev LayerRead := Space → ℤ → LogCircleL2 →L[ℝ] ℂ

/-- Data actually needed from a moving layer operator at a single slice. -/
structure LayerAt (r : ℝ) (A : LayerRead) : Prop where
  continuous : ∀ j, ContinuousAt (fun g => A g j) 0
  base : ∀ (f : LogCircleL2) (j : ℤ), A 0 j f =
    fourierCoeff (fun u => WallDiagonal.layer f (diskSource 0 r u)) j

theorem total_coeff_deriv {r : ℝ} (hr : 0 < r) (hz : besselJ1 r = 0)
    (hx : x ∈ Icc 0 (2*gap)) (hs : 4 ≤ s) {A : LayerRead} (hA : LayerAt r A)
    {ρ : Space → LogCircleL2} (h0 : ρ 0 = 0) (g : Space) {f : LogCircleL2}
    (hd : HasDerivAt (fun t : ℝ => ρ (t • g)) f 0) (j : ℤ) :
    HasDerivAt (fun t : ℝ =>
      fourierCoeff (incoming r x s (t • g)) j + A (t • g) j (ρ (t • g)))
      (fourierCoeff (first r x s g f) j) 0 := by
  have hc : ContinuousAt (fun t : ℝ => A (t • g) j) 0 := by
    have hsm : ContinuousAt (fun t : ℝ => t • g) 0 := by fun_prop
    exact (hA.continuous j).comp_of_eq hsm (zero_smul _ _)
  have hl := zero_density_derivative (A := fun t : ℝ => A (t • g) j)
    (ρ := fun t : ℝ => ρ (t • g)) (by simp [h0]) hd hc
  rw [zero_smul, hA.base] at hl
  refine ((incoming_coeff_deriv hr hz hx hs g j).add hl).congr_deriv ?_
  exact (congrFun (fourierCoeff.add (integrableC (incident_continuous _ _ _ _ _))
    (integrableC ((WallDiagonal.layer_continuous f).comp (diskSource_continuous 0 r)))) j).symm


/-- Reduce the direction hypotheses to the local equations of the physical
problem, a differentiable density and two continuous families of layer
coefficients. The equations need only hold in a neighbourhood of zero. -/
theorem variations_of_layers {V : Type*} (hs : 4 ≤ s)
    {u : Space × V → ℤ → ℝ → ℂ} {v₀ : V}
    {A B : LayerRead} (hA : LayerAt a A) (hB : LayerAt b B)
    {ρ : Space → LogCircleL2} (h0 : ρ 0 = 0) (hd : DifferentiableAt ℝ ρ 0)
    (hin : ∀ᶠ y in 𝓝 (0 : Space), ∀ j : ℤ,
      fourierCoeff (incoming a 0 s y) j + A y j (ρ y) = 0)
    (hout : ∀ᶠ y in 𝓝 (0 : Space), ∀ j : ℤ, u (y, v₀) j gap =
      fourierCoeff (incoming b gap s y) j + B y j (ρ y)) :
    Variations s u v₀ := by
  intro g
  have hs₀ : HasDerivAt (fun t : ℝ => t • g) g 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const g
  have ht : Tendsto (fun t : ℝ => t • g) (𝓝 0) (𝓝 (0 : Space)) := by
    simpa only [zero_smul] using hs₀.continuousAt.tendsto
  have hρ : HasDerivAt (fun t : ℝ => ρ (t • g)) (fderiv ℝ ρ 0 g) 0 := by
    have he : HasFDerivAt ρ (fderiv ℝ ρ 0) ((0 : ℝ) • g) := by
      rw [zero_smul]
      exact hd.hasFDerivAt
    exact he.comp_hasDerivAt 0 hs₀
  have hp := gap_pos
  obtain ⟨ha, hab, hza, hzb, _⟩ := besselJ1_first_two
  refine ⟨fderiv ℝ ρ 0 g, zero_of_coeff (first_continuous a 0 s g _) (fun j => ?_), fun j => ?_⟩
  · have hi := total_coeff_deriv ha hza ⟨le_rfl, by positivity⟩ hs hA h0 g hρ j
    have hz : HasDerivAt (fun _ : ℝ => (0 : ℂ))
        (fourierCoeff (innerFirst s g (fderiv ℝ ρ 0 g)) j) 0 := by
      apply hi.congr_of_eventuallyEq
      filter_upwards [ht.eventually hin] with t h
      exact (h j).symm
    exact hz.unique (hasDerivAt_const _ _)
  · apply (total_coeff_deriv (ha.trans hab) hzb ⟨hp.le, by linarith⟩ hs hB h0 g hρ j).congr_of_eventuallyEq
    filter_upwards [ht.eventually hout] with t h
    exact h j


/-! ## Evaluation of the two operator families used by the wall construction -/

def traceRead (j : ℤ) : CircleSelf.Trace →L[ℂ] ℂ :=
  (WallDiagonal.weight j.natAbs)⁻¹ •
    ((lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 j).comp WallDiagonal.coordinates.toContinuousLinearMap)

theorem traceRead_apply (j : ℤ) (q : CircleSelf.Trace) :
    traceRead j q = fourierCoeff (CircleSelf.trace q) j := by
  change (WallDiagonal.weight j.natAbs)⁻¹ * WallDiagonal.coordinates q j = _
  rw [WallDiagonal.coordinates_apply, inv_mul_cancel_left₀ (WallDiagonal.weight_ne _)]

section Readouts

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

def layerRead (P : ℤ → Y →L[ℂ] ℂ) (A : Space → LogCircleL2 →L[ℂ] Y) : LayerRead :=
  fun g j => ((P j).comp (A g)).restrictScalars ℝ

theorem layerAt_of_linear {r : ℝ} (P : ℤ → Y →L[ℂ] ℂ)
    {A : Space → LogCircleL2 →L[ℂ] Y} (hA : ContinuousAt A 0)
    (h0 : ∀ f j, P j (A 0 f) =
      fourierCoeff (fun u => WallDiagonal.layer f (diskSource 0 r u)) j) :
    LayerAt r (layerRead P A) := by
  constructor
  · intro j
    have h := (continuousAt_const (y := P j)).clm_comp hA
    exact (ContinuousLinearMap.restrictScalarsL ℂ LogCircleL2 ℂ ℝ ℝ).continuous.continuousAt.comp h
  · exact h0

end Readouts

/-- At the singular inner boundary the base operator is identified in H¹. -/
theorem inner_layerAt {A : Space → LogCircleL2 →L[ℂ] CircleSelf.Trace}
    (hA : ContinuousAt A 0) (h0 : A 0 = WallDiagonal.equiv.toContinuousLinearMap) :
    LayerAt a (layerRead traceRead A) := by
  refine layerAt_of_linear traceRead hA (fun f j => ?_)
  rw [h0, traceRead_apply]
  exact congrFun (fourierCoeff_congr_ae (WallDiagonal.equiv_ae f)) j

/-- On the outer circle it is sufficient to have a continuous angular trace. -/
theorem outer_layerAt {B : Space → LogCircleL2 →L[ℂ] C(LogTheta, ℂ)}
    (hB : ContinuousAt B 0)
    (h0 : ∀ f u, B 0 f u = WallDiagonal.layer f (diskSource 0 b u)) :
    LayerAt b (layerRead read B) := by
  refine layerAt_of_linear read hB (fun f j => ?_)
  rw [read_apply]
  exact congrFun (fourierCoeff_congr_ae (Eventually.of_forall (h0 f))) j


/-- Version using the actual split H¹ trace and the continuous middle trace.
No derivatives of the two layer families are assumed. -/
theorem variations_of_operators {V : Type*} (hs : 4 ≤ s)
    {u : Space × V → ℤ → ℝ → ℂ} {v₀ : V}
    {A : Space → LogCircleL2 →L[ℂ] CircleSelf.Trace}
    {B : Space → LogCircleL2 →L[ℂ] C(LogTheta, ℂ)}
    (hA : ContinuousAt A 0) (hA0 : A 0 = WallDiagonal.equiv.toContinuousLinearMap)
    (hB : ContinuousAt B 0)
    (hB0 : ∀ f t, B 0 f t = WallDiagonal.layer f (diskSource 0 b t))
    {ρ : Space → LogCircleL2} (h0 : ρ 0 = 0) (hd : DifferentiableAt ℝ ρ 0)
    (hin : ∀ᶠ y in 𝓝 (0 : Space),
      incoming a 0 s y + CircleSelf.trace (A y (ρ y)) =ᵐ[logCircleMeasure] 0)
    (hout : ∀ᶠ y in 𝓝 (0 : Space), ∀ j : ℤ, u (y, v₀) j gap =
      fourierCoeff (incoming b gap s y + ⇑(B y (ρ y))) j) :
    Variations s u v₀ := by
  refine variations_of_layers hs (inner_layerAt hA hA0) (outer_layerAt hB hB0) h0 hd ?_ ?_
  · filter_upwards [hin] with y hy
    intro j
    have ht (q : CircleSelf.Trace) : Integrable (CircleSelf.trace q) logCircleMeasure :=
      (integrable_const q.1).add ((Lp.memLp q.2.val.1).integrable (by norm_num))
    have he := congrFun (fourierCoeff_congr_ae hy) j
    rw [fourierCoeff.add (integrableC (incoming_continuous ..)) (ht _), Pi.add_apply] at he
    change fourierCoeff (incoming a 0 s y) j + traceRead j (A y (ρ y)) = 0
    rw [traceRead_apply, he]
    simp [fourierCoeff]
  · filter_upwards [hout] with y hy
    intro j
    rw [hy, fourierCoeff.add (integrableC (incoming_continuous ..))
      (integrableC (B y (ρ y)).continuous), Pi.add_apply]
    rfl


theorem incoming_zero {r : ℝ} (hr : 0 < r) (hz : besselJ1 r = 0)
    (hx : x ∈ Icc 0 (2*gap)) (hs : 4 ≤ s) : incoming r x s 0 = 0 := by
  funext u
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective u
  rw [incoming, moving_real r hx hs, recoveredWall, map_zero, add_zero, mul_one, besselV0,
    norm_mul, Complex.norm_of_nonneg hr.le, show ‖wallPhase θ‖ = 1 from
      Complex.norm_exp_ofReal_mul_I θ, mul_one, hz, Complex.ofReal_zero, zero_mul, zero_div]
  rfl

/-- The circular inverse and the zeroth-order equation force the vanishing
density used in the operator product rule. -/
theorem density_zero (hs : 4 ≤ s)
    {A : Space → LogCircleL2 →L[ℂ] CircleSelf.Trace}
    (hA0 : A 0 = WallDiagonal.equiv.toContinuousLinearMap)
    {ρ : Space → LogCircleL2}
    (hin : ∀ᶠ y in 𝓝 (0 : Space),
      incoming a 0 s y + CircleSelf.trace (A y (ρ y)) =ᵐ[logCircleMeasure] 0) :
    ρ 0 = 0 := by
  have h := hin.self_of_nhds
  have hg := gap_pos
  rw [incoming_zero besselJ1_first_two.1 besselJ1_first_two.2.2.1 ⟨le_rfl, by positivity⟩ hs,
    zero_add, hA0] at h
  apply WallDiagonal.equiv.injective
  rw [map_zero]
  apply CircleSelf.trace_ext
  refine h.trans ?_
  filter_upwards [Lp.coeFn_zero ℂ 2 logCircleMeasure] with u hu
  change (0 : ℂ) = (0 : ℂ) + (0 : LogCircleL2) u
  rw [zero_add, hu]
  rfl


end FPW.WallVariation

