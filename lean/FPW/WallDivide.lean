import FPW.WarpCylinder
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Algebra.Ring.GeomSum

noncomputable section

namespace FPW.WallDivide

open ModeBanach WarpCylinder
open scoped Topology

abbrev XY := ℝ × ℝ
abbrev B := BoundedContinuousFunction XY ℂ
abbrev G := (ℝ × ℝ) →L[ℝ] ℂ

/-! Each signed Laurent power has an exact finite divided difference
on the full torus. We sum both the values and the real Fréchet derivatives.
All bounds hold on the diagonal and its periodic translates. -/

private def axis (k l : ℤ) : G :=
  (k : ℂ) • (Complex.I • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ))) +
  (l : ℂ) • (Complex.I • (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)))

private theorem axis_apply (k l : ℤ) (x : XY) :
    axis k l x = (k : ℂ) * ((x.1 : ℂ) * Complex.I) + (l : ℂ) * ((x.2 : ℂ) * Complex.I) := by
  change (k : ℂ) * (Complex.I * (x.1 : ℂ)) + (l : ℂ) * (Complex.I * (x.2 : ℂ)) = _
  ring

private theorem axis_bound (k l : ℤ) :
    ‖axis k l‖ ≤ |(k : ℝ)| + |(l : ℝ)| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro x
  rw [axis_apply, add_mul]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_intCast, Complex.norm_real, Complex.norm_I, mul_one]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))

private def atom (k l : ℤ) (x : XY) : ℂ := Complex.exp (axis k l x)

private def grad (k l : ℤ) (x : XY) : G := atom k l x • axis k l

private theorem atom_phase (k l : ℤ) (x : XY) :
    atom k l x = wallPhase x.1 ^ k * wallPhase x.2 ^ l := by
  rw [atom, axis_apply, Complex.exp_add, Complex.exp_int_mul, Complex.exp_int_mul]
  rfl

private theorem atom_norm (k l : ℤ) (x : XY) : ‖atom k l x‖ = 1 := by
  rw [atom_phase, norm_mul, norm_zpow, norm_zpow, wallPhase, wallPhase,
    Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, one_zpow, one_zpow, mul_one]

private theorem atom_diff (k l : ℤ) (x : XY) :
    HasFDerivAt (atom k l) (grad k l x) x :=
  (axis k l).hasFDerivAt.cexp

private theorem grad_bound (k l : ℤ) (x : XY) :
    ‖grad k l x‖ ≤ |(k : ℝ)| + |(l : ℝ)| := by
  rw [grad, norm_smul, atom_norm, one_mul]
  exact axis_bound k l

private def freq (m : ℤ) (i : ℕ) : ℤ :=
  if 0 ≤ m then (i : ℤ) else -((i : ℤ)+1)

private def sign (m : ℤ) : ℂ := if 0 ≤ m then 1 else -1

private def poly {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℤ → ℤ → XY → E) (m : ℤ) (x : XY) : E :=
  sign m • ∑ i ∈ Finset.range m.natAbs,
    f (freq m i) (freq m (m.natAbs-1-i)) x

private theorem poly_diff (m : ℤ) (x : XY) :
    HasFDerivAt (poly atom m) (poly grad m x) x := by
  unfold poly
  exact (HasFDerivAt.fun_sum (fun i _ =>
    atom_diff (freq m i) (freq m (m.natAbs-1-i)) x)).fun_const_smul (sign m)

private theorem poly_continuous {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℤ → ℤ → XY → E} (hf : ∀ k l, Continuous (f k l)) (m : ℤ) :
    Continuous (poly f m) :=
  continuous_const.smul (continuous_finsetSum _ fun _ _ => hf _ _)

private theorem freq_le (m : ℤ) {i : ℕ} (hi : i < m.natAbs) :
    |(freq m i : ℝ)| ≤ (m.natAbs : ℝ) := by
  rw [freq]
  split
  · rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hi.le
  · rw [Int.cast_neg, abs_neg, Int.cast_add, Int.cast_natCast, Int.cast_one,
      abs_of_nonneg (by positivity)]
    exact_mod_cast hi

private theorem poly_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℤ → ℤ → XY → E}
    (hf : ∀ k l x, ‖f k l x‖ ≤ 1 + |(k : ℝ)| + |(l : ℝ)|) (n : ℤ) (x : XY) :
    ‖poly f (n+1) x‖ ≤ 3 * (1 + |(n : ℝ)|)^2 := by
  let m := n+1
  have hm : (m.natAbs : ℝ) ≤ 1 + |(n : ℝ)| := by
    change stripFreq (n+1) ≤ _
    rw [stripFreq_eq, Int.cast_add, Int.cast_one, add_comm (1 : ℝ)]
    simpa only [abs_one] using abs_add_le (n : ℝ) 1
  have hsign : ‖sign m‖ = 1 := by unfold sign; split <;> simp
  change ‖poly f m x‖ ≤ _
  rw [poly, norm_smul, hsign, one_mul]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ Finset.range m.natAbs, 3 * (1 + |(n : ℝ)|) := by
      refine Finset.sum_le_sum ?_
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hj : m.natAbs-1-i < m.natAbs := by omega
      refine (hf _ _ _).trans ?_
      linarith [freq_le m hi', freq_le m hj, abs_nonneg (n : ℝ)]
    _ = m.natAbs * (3 * (1 + |(n : ℝ)|)) := by simp
    _ ≤ (1 + |(n : ℝ)|) * (3 * (1 + |(n : ℝ)|)) :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    _ = _ := by ring

private theorem poly_atom (n : ℤ) (x : XY) :
    ‖poly atom (n+1) x‖ ≤ 3 * (1 + |(n : ℝ)|)^2 :=
  poly_bound (fun k l x => by rw [atom_norm]; linarith [abs_nonneg (k : ℝ), abs_nonneg (l : ℝ)]) n x

private theorem poly_grad (n : ℤ) (x : XY) :
    ‖poly grad (n+1) x‖ ≤ 3 * (1 + |(n : ℝ)|)^2 :=
  poly_bound (fun k l x => (grad_bound k l x).trans (by linarith)) n x

private theorem inverse_succ (z : ℂ) (i : ℕ) :
    z ^ (-((i : ℤ)+1)) = z⁻¹ * (z⁻¹)^i := by
  rw [show (i : ℤ)+1 = ((i+1 : ℕ) : ℤ) by simp, zpow_neg, zpow_natCast, ← inv_pow,
    pow_succ']

private theorem inverse_sum (p q : ℂ) (hp : p ≠ 0) (hq : q ≠ 0) (m : ℕ) :
    -(∑ i ∈ Finset.range m,
      p ^ (-((i : ℤ)+1)) * q ^ (-(((m-1-i : ℕ) : ℤ)+1))) * (p-q) =
      (p⁻¹)^m - (q⁻¹)^m := by
  have he : (∑ i ∈ Finset.range m,
      p ^ (-((i : ℤ)+1)) * q ^ (-(((m-1-i : ℕ) : ℤ)+1))) =
      p⁻¹ * q⁻¹ * (∑ i ∈ Finset.range m, (p⁻¹)^i * (q⁻¹)^(m-1-i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [inverse_succ, inverse_succ]
    ring
  rw [he, ← geom_sum₂_mul, inv_sub_inv' hp hq]
  ring

private theorem poly_mul (m : ℤ) (x : XY) :
    poly atom m x * (wallPhase x.1 - wallPhase x.2) =
      wallPhase x.1 ^ m - wallPhase x.2 ^ m := by
  by_cases h : 0 ≤ m
  · simp only [poly, sign, freq, if_pos h, one_smul, atom_phase, zpow_natCast]
    have hm : (m.natAbs : ℤ) = m := by omega
    rw [geom_sum₂_mul, ← zpow_natCast, ← zpow_natCast, hm]
  · simp only [poly, sign, freq, if_neg h, neg_smul, one_smul, atom_phase]
    have hm : -((m.natAbs : ℤ)) = m := by omega
    rw [inverse_sum (wallPhase x.1) (wallPhase x.2)
      (Complex.exp_ne_zero _) (Complex.exp_ne_zero _), inv_pow, inv_pow,
      ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_neg, hm]

private theorem phase_periodic (t : ℝ) :
    wallPhase (t + 2 * Real.pi) = wallPhase t := by
  rw [wallPhase, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, add_mul]
  exact Complex.exp_periodic _

private theorem poly_eq_of_phase {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℤ → ℤ → XY → E} {x y : XY} (he : ∀ k l, f k l x = f k l y) (m : ℤ) :
    poly f m x = poly f m y := by
  simp only [poly, he]

private theorem atom_eq_of_phase {x y : XY}
    (h : wallPhase x.1 = wallPhase y.1) (h' : wallPhase x.2 = wallPhase y.2) (k l : ℤ) :
    atom k l x = atom k l y := by
  rw [atom_phase, atom_phase, h, h']


/-! Uniform estimates and real linearity in the packed shape. -/

variable {L : ℝ} {s : ℕ}

private theorem coeff_bound (hL : 0 ≤ L) (hs : 4 ≤ s) (u : ModeBanach.Space) (n : ℤ) :
    ‖coeff L s u n‖ * (1 + |(n : ℝ)|)^2 ≤ 12 * ‖u‖ * decay n := by
  have hg := coeff_shapeData hL s u
  have h0 := coefficient_majorant hg hs (by decide : 0 ≤ 2) n
  have h1 := coefficient_majorant hg hs (by decide : 1 ≤ 2) n
  have h2 := coefficient_majorant hg hs (by decide : 2 ≤ 2) n
  have hd : 0 ≤ decay n := by unfold decay; positivity
  calc
    _ ≤ ‖coeff L s u n‖ * (1 + |(n : ℝ)|)^2 * height (2*L) n :=
      le_mul_of_one_le_right (by positivity) (height_ge_one _ _)
    _ ≤ 4 * (shapeSize (2*L) s (coeff L s u) * decay n) := by
      linarith only [h0, h1, h2]
    _ ≤ 4 * (3 * ‖u‖ * decay n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (coeff_shapeSize hL s u) hd) (by norm_num)
    _ = _ := by ring

private def bound (a : ℝ) (u : ModeBanach.Space) (n : ℤ) : ℝ :=
  (36 * |a| * ‖u‖) * decay n

private theorem summable_bound (a : ℝ) (u : ModeBanach.Space) :
    Summable (bound a u) := decay_summable.mul_left _

section Series

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private def term (f : ℤ → XY → E) (a L : ℝ) (s : ℕ) (u : ModeBanach.Space)
    (n : ℤ) (x : XY) : E :=
  ((a : ℂ) * coeff L s u n) • f (n+1) x

private theorem term_bound {f : ℤ → XY → E}
    (hf : ∀ n x, ‖f (n+1) x‖ ≤ 3 * (1 + |(n : ℝ)|)^2)
    (a : ℝ) (hL : 0 ≤ L) (hs : 4 ≤ s) (u : ModeBanach.Space) (n : ℤ) (x : XY) :
    ‖term f a L s u n x‖ ≤ bound a u n := by
  rw [term, norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ |a| * ‖coeff L s u n‖ * (3 * (1 + |(n : ℝ)|)^2) :=
      mul_le_mul_of_nonneg_left (hf n x) (by positivity)
    _ = 3 * |a| * (‖coeff L s u n‖ * (1 + |(n : ℝ)|)^2) := by ring
    _ ≤ 3 * |a| * (12 * ‖u‖ * decay n) :=
      mul_le_mul_of_nonneg_left (coeff_bound hL hs u n) (by positivity)
    _ = _ := by unfold bound; ring

variable [CompleteSpace E]

private theorem term_summable {f : ℤ → XY → E}
    (hf : ∀ n x, ‖f (n+1) x‖ ≤ 3 * (1 + |(n : ℝ)|)^2)
    (a : ℝ) (hL : 0 ≤ L) (hs : 4 ≤ s) (u : ModeBanach.Space) (x : XY) :
    Summable (fun n => term f a L s u n x) :=
  Summable.of_norm_bounded (summable_bound a u) (fun n => term_bound hf a hL hs u n x)

omit [CompleteSpace E] in
private theorem sum_bound {f : ℤ → XY → E}
    (hf : ∀ n x, ‖f (n+1) x‖ ≤ 3 * (1 + |(n : ℝ)|)^2)
    (a : ℝ) (hL : 0 ≤ L) (hs : 4 ≤ s) (u : ModeBanach.Space) (x : XY) :
    ‖∑' n, term f a L s u n x‖ ≤ (36 * |a| * ∑' n, decay n) * ‖u‖ := by
  have ht : Summable (fun n => ‖term f a L s u n x‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => term_bound hf a hL hs u n x) (summable_bound a u)
  refine (norm_tsum_le_tsum_norm ht).trans ((ht.tsum_le_tsum
    (fun n => term_bound hf a hL hs u n x) (summable_bound a u)).trans_eq ?_)
  unfold bound
  rw [tsum_mul_left]
  ring

private def sumBCF {f : ℤ → XY → E} (hc : ∀ m, Continuous (f m))
    (hf : ∀ n x, ‖f (n+1) x‖ ≤ 3 * (1 + |(n : ℝ)|)^2)
    (a : ℝ) (hL : 0 ≤ L) (hs : 4 ≤ s) (u : ModeBanach.Space) :
    BoundedContinuousFunction XY E :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => ∑' n, term f a L s u n x)
    (continuous_tsum (f := term f a L s u)
      (fun n => continuous_const.smul (hc (n+1))) (summable_bound a u)
      (term_bound hf a hL hs u)) _ (sum_bound hf a hL hs u)

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

private def sumCLM {f : ℤ → XY → E} (hc : ∀ m, Continuous (f m))
    (hf : ∀ n x, ‖f (n+1) x‖ ≤ 3 * (1 + |(n : ℝ)|)^2)
    (a : ℝ) (hL : 0 ≤ L) (hs : 4 ≤ s) :
    ModeBanach.Space →L[ℝ] BoundedContinuousFunction XY E := by
  let A : ModeBanach.Space →ₗ[ℝ] BoundedContinuousFunction XY E :=
    { toFun := sumBCF hc hf a hL hs
      map_add' := by
        intro u v
        apply BoundedContinuousFunction.ext
        intro x
        change ∑' n, term f a L s (u+v) n x =
          (∑' n, term f a L s u n x) + ∑' n, term f a L s v n x
        rw [← (term_summable hf a hL hs u x).tsum_add (term_summable hf a hL hs v x)]
        simp only [term, coeff_add, Pi.add_apply, mul_add, add_smul]
      map_smul' := by
        intro r u
        apply BoundedContinuousFunction.ext
        intro x
        change ∑' n, term f a L s (r • u) n x = r • ∑' n, term f a L s u n x
        rw [← (term_summable hf a hL hs u x).tsum_const_smul r]
        apply tsum_congr
        intro n
        rw [term, term, coeff_smul, Pi.smul_apply, mul_smul_comm, smul_assoc] }
  exact A.mkContinuous (36 * |a| * ∑' n, decay n)
    (fun u => BoundedContinuousFunction.norm_le_of_nonempty.mpr (sum_bound hf a hL hs u))

end Series

/-- Value and joint derivative, with operator norm convergence on the entire plane. -/
def correction (a : ℝ) (hL : 0 ≤ L) (hs : 4 ≤ s) : ModeBanach.Space →L[ℝ] B :=
  sumCLM (poly_continuous (fun k l => continuous_iff_continuousAt.mpr
    (fun x => (atom_diff k l x).continuousAt))) poly_atom a hL hs

def gradient (a : ℝ) (hL : 0 ≤ L) (hs : 4 ≤ s) :
    ModeBanach.Space →L[ℝ] BoundedContinuousFunction XY G :=
  sumCLM (poly_continuous (f := grad) (fun k l =>
    (continuous_iff_continuousAt.mpr (fun x => (atom_diff k l x).continuousAt)).smul
      continuous_const)) poly_grad a hL hs

def correction₁ (a : ℝ) (hL : 0 ≤ L) (hs : 4 ≤ s) : ModeBanach.Space →L[ℝ] B :=
  (ContinuousLinearMap.compLeftContinuousBounded XY
    (ContinuousLinearMap.apply ℝ ℂ (1,0))).comp (gradient a hL hs)

def correction₂ (a : ℝ) (hL : 0 ≤ L) (hs : 4 ≤ s) : ModeBanach.Space →L[ℝ] B :=
  (ContinuousLinearMap.compLeftContinuousBounded XY
    (ContinuousLinearMap.apply ℝ ℂ (0,1))).comp (gradient a hL hs)

/-- The extended divided difference, expressed as a constant plus a bounded real-linear map. -/
def D (a : ℝ) (hL : 0 ≤ L) (hs : 4 ≤ s) (u : ModeBanach.Space) : B :=
  BoundedContinuousFunction.const XY (a : ℂ) + correction a hL hs u


theorem D_apply (a : ℝ) (hL : 0 ≤ L) (hs : 4 ≤ s) (u : ModeBanach.Space) (x : XY) :
    D a hL hs u x = (a : ℂ) + correction a hL hs u x := rfl

theorem D_hasFDerivAt (a : ℝ) (hL : 0 ≤ L) (hs : 4 ≤ s)
    (u : ModeBanach.Space) (x : XY) :
    HasFDerivAt (D a hL hs u) (gradient a hL hs u x) x := by
  have h := hasFDerivAt_tsum (f := term (poly atom) a L s u)
    (f' := term (poly grad) a L s u) (summable_bound a u)
    (fun n z => (poly_diff (n+1) z).fun_const_smul ((a : ℂ) * coeff L s u n))
    (term_bound poly_grad a hL hs u) (term_summable poly_atom a hL hs u x) x
  exact h.const_add (a : ℂ)

theorem D_C1 (a : ℝ) (hL : 0 ≤ L) (hs : 4 ≤ s) (u : ModeBanach.Space) :
    ContDiff ℝ 1 (D a hL hs u) := by
  refine contDiff_one_iff_fderiv.mpr
    ⟨fun x => (D_hasFDerivAt a hL hs u x).differentiableAt, ?_⟩
  exact (gradient a hL hs u).continuous.congr (fun x =>
    (D_hasFDerivAt a hL hs u x).fderiv.symm)

theorem D_hasDerivAt_fst (a : ℝ) (hL : 0 ≤ L) (hs : 4 ≤ s)
    (u : ModeBanach.Space) (t v : ℝ) :
    HasDerivAt (fun y => D a hL hs u (y,v)) (correction₁ a hL hs u (t,v)) t :=
  (D_hasFDerivAt a hL hs u (t,v)).comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t v))

theorem D_hasDerivAt_snd (a : ℝ) (hL : 0 ≤ L) (hs : 4 ≤ s)
    (u : ModeBanach.Space) (t v : ℝ) :
    HasDerivAt (fun y => D a hL hs u (t,y)) (correction₂ a hL hs u (t,v)) v :=
  (D_hasFDerivAt a hL hs u (t,v)).comp_hasDerivAt v
    ((hasDerivAt_const v t).prodMk (hasDerivAt_id' v))

theorem D_eq_of_phase (a : ℝ) (hL : 0 ≤ L) (hs : 4 ≤ s) (u : ModeBanach.Space)
    {x y : XY} (h : wallPhase x.1 = wallPhase y.1) (h' : wallPhase x.2 = wallPhase y.2) :
    D a hL hs u x = D a hL hs u y := by
  change (a : ℂ) + (∑' n, term (poly atom) a L s u n x) =
    (a : ℂ) + (∑' n, term (poly atom) a L s u n y)
  simp only [term, poly_eq_of_phase (atom_eq_of_phase h h')]

theorem gradient_eq_of_phase (a : ℝ) (hL : 0 ≤ L) (hs : 4 ≤ s) (u : ModeBanach.Space)
    {x y : XY} (h : wallPhase x.1 = wallPhase y.1) (h' : wallPhase x.2 = wallPhase y.2) :
    gradient a hL hs u x = gradient a hL hs u y := by
  have he : ∀ k l, grad k l x = grad k l y := by
    intro k l
    rw [grad, grad, atom_eq_of_phase h h']
  change (∑' n, term (poly grad) a L s u n x) = (∑' n, term (poly grad) a L s u n y)
  simp only [term, poly_eq_of_phase he]

theorem D_periodic_fst (a : ℝ) (hL : 0 ≤ L) (hs : 4 ≤ s) (u : ModeBanach.Space) (v : ℝ) :
    Function.Periodic (fun t => D a hL hs u (t,v)) (2 * Real.pi) :=
  fun t => D_eq_of_phase a hL hs u (x := (t + 2 * Real.pi, v)) (y := (t,v))
    (phase_periodic t) rfl

theorem D_periodic_snd (a : ℝ) (hL : 0 ≤ L) (hs : 4 ≤ s) (u : ModeBanach.Space) (t : ℝ) :
    Function.Periodic (fun v => D a hL hs u (t,v)) (2 * Real.pi) :=
  fun v => D_eq_of_phase a hL hs u (x := (t, v + 2 * Real.pi)) (y := (t,v))
    rfl (phase_periodic v)

private theorem phase_coord (t : ℝ) : Complex.exp (coord 0 t) = wallPhase t := by
  simp [coord, wallPhase]

private theorem term_mul_sub (a L : ℝ) (s : ℕ) (u : ModeBanach.Space) (n : ℤ) (t v : ℝ) :
    term (poly atom) a L s u n (t,v) * (wallPhase t - wallPhase v) =
      ((a : ℂ) * wallPhase t) * mode (coeff L s u) 0 n (coord 0 t) -
      ((a : ℂ) * wallPhase v) * mode (coeff L s u) 0 n (coord 0 v) := by
  rw [term, smul_eq_mul, mul_assoc, poly_mul (n+1) (t,v)]
  have ht : wallPhase t ≠ 0 := Complex.exp_ne_zero _
  have hv : wallPhase v ≠ 0 := Complex.exp_ne_zero _
  simp only [mode, pow_zero, one_mul, Complex.exp_int_mul, phase_coord, zpow_add₀ ht,
    zpow_add₀ hv, zpow_one]
  ring

theorem D_mul_sub (a : ℝ) (hL : 0 ≤ L) (hs : 4 ≤ s)
    (u : ModeBanach.Space) (t v : ℝ) :
    D a hL hs u (t,v) * (wallPhase t - wallPhase v) =
      P a (coeff L s u) (coord 0 t) - P a (coeff L s u) (coord 0 v) := by
  have h (y : ℝ) := (mode_summable (coeff_shapeData hL s u) hs (by decide : 0 ≤ 2)
    (coord_mem (show (0 : ℝ) ∈ Set.Icc 0 (2*L) from ⟨le_rfl, by positivity⟩) y)).mul_left
      ((a : ℂ) * wallPhase y)
  change ((a : ℂ) + (∑' n, term (poly atom) a L s u n (t,v))) *
    (wallPhase t - wallPhase v) = _
  rw [add_mul, ← tsum_mul_right]
  simp only [term_mul_sub]
  rw [(h t).tsum_sub (h v), tsum_mul_left, tsum_mul_left, P, P, phase_coord, phase_coord]
  unfold jet
  ring

theorem D_eq_div (a : ℝ) (hL : 0 ≤ L) (hs : 4 ≤ s)
    (u : ModeBanach.Space) {t v : ℝ} (hne : wallPhase t ≠ wallPhase v) :
    D a hL hs u (t,v) =
      (P a (coeff L s u) (coord 0 t) - P a (coeff L s u) (coord 0 v)) /
      (wallPhase t - wallPhase v) :=
  (eq_div_iff (sub_ne_zero.mpr hne)).mpr (D_mul_sub a hL hs u t v)

theorem D_wall_mul_sub (a : ℝ) (hL : 0 ≤ L) (hs : 4 ≤ s)
    (u : ModeBanach.Space) (t v : ℝ) :
    D a hL hs u (t,v) * (wallPhase t - wallPhase v) =
      recoveredWall a (ev L 0 s) u t - recoveredWall a (ev L 0 s) u v := by
  rw [D_mul_sub, P_inner a hL u hs, P_inner a hL u hs]


/-- At coincidence the extension is exactly the tangent ratio. -/
theorem D_diag_mul (a : ℝ) (hL : 0 ≤ L) (hs : 4 ≤ s)
    (u : ModeBanach.Space) (t : ℝ) :
    D a hL hs u (t,t) * wallPhase t = P₁ a (coeff L s u) (coord 0 t) := by
  have hphase : HasDerivAt wallPhase (Complex.I * wallPhase t) t := by
    have hh := (coord_hasDerivAt_t 0 t).cexp
    have hc : (fun y => Complex.exp (coord 0 y)) = wallPhase := funext phase_coord
    rw [hc, phase_coord, mul_comm] at hh
    exact hh
  have hp := (P_t a (coeff_shapeData hL s u) hs
    (show (0 : ℝ) ∈ Set.Icc 0 (2*L) from ⟨le_rfl, by positivity⟩) t).sub_const
      (P a (coeff L s u) (coord 0 t))
  have he := (D_hasDerivAt_fst a hL hs u t t).mul (hphase.sub_const (wallPhase t))
  have he' : HasDerivAt
      (fun y => P a (coeff L s u) (coord 0 y) - P a (coeff L s u) (coord 0 t))
      (correction₁ a hL hs u (t,t) * (wallPhase t - wallPhase t) +
      D a hL hs u (t,t) * (Complex.I * wallPhase t)) t :=
    he.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun y =>
      (D_mul_sub a hL hs u y t).symm))
  have h := he'.unique hp
  rw [sub_self, mul_zero, zero_add, mul_left_comm] at h
  exact mul_left_cancel₀ Complex.I_ne_zero h

theorem D_diag (a : ℝ) (hL : 0 ≤ L) (hs : 4 ≤ s)
    (u : ModeBanach.Space) (t : ℝ) :
    D a hL hs u (t,t) = P₁ a (coeff L s u) (coord 0 t) / wallPhase t :=
  (eq_div_iff (show wallPhase t ≠ 0 from Complex.exp_ne_zero _)).mpr
    (D_diag_mul a hL hs u t)

theorem D_ne_zero {a : ℝ} (ha : 0 < a) (hL : 0 ≤ L) (hs : 4 ≤ s)
    {u : ModeBanach.Space} (hsmall : WarpCylinder.Small (2*L) s (coeff L s u))
    (t v : ℝ) : D a hL hs u (t,v) ≠ 0 := by
  have hx : (0 : ℝ) ∈ Set.Icc 0 (2*L) := ⟨le_rfl, by positivity⟩
  have hg := coeff_shapeData hL s u
  by_cases h : wallPhase t = wallPhase v
  · rw [D_eq_of_phase a hL hs u (x := (t,v)) (y := (t,t)) rfl h.symm, D_diag]
    exact div_ne_zero (P₁_ne_zero ha hg hs hsmall (coord_mem hx t)) (Complex.exp_ne_zero _)
  · rw [D_eq_div a hL hs u h]
    refine div_ne_zero (sub_ne_zero.mpr ?_) (sub_ne_zero.mpr h)
    rw [Ne, P_eq_iff_exp_eq ha hg hs hsmall (coord_mem hx t) (coord_mem hx v),
      phase_coord, phase_coord]
    exact h

theorem correction_norm (a : ℝ) (hL : 0 ≤ L) (hs : 4 ≤ s) (u : ModeBanach.Space) :
    ‖correction a hL hs u‖ ≤ (36 * |a| * ∑' n, decay n) * ‖u‖ :=
  BoundedContinuousFunction.norm_le_of_nonempty.mpr (sum_bound poly_atom a hL hs u)

theorem gradient_norm (a : ℝ) (hL : 0 ≤ L) (hs : 4 ≤ s) (u : ModeBanach.Space) :
    ‖gradient a hL hs u‖ ≤ (36 * |a| * ∑' n, decay n) * ‖u‖ :=
  BoundedContinuousFunction.norm_le_of_nonempty.mpr (sum_bound poly_grad a hL hs u)


end FPW.WallDivide

