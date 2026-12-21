import FPW.HankelPhysical
import FPW.NicholsonDtN
import FPW.BesselAsymptotic
import FPW.ModeBanach

/-!
# The outgoing cylindrical modes at all integer orders

Start with the Gaussian representation of the outgoing order-zero function.
The first order is its negative derivative. Differentiating the adjacent
order recurrence gives the first-order system and the Bessel equation.
-/

noncomputable section
open Filter Complex
open scoped Real Topology ComplexConjugate

namespace FPW.Hankel

def prefactor : ℂ := (1 - I) / (Real.pi : ℂ)

theorem prefactor_ne : prefactor ≠ 0 := by
  refine div_ne_zero (sub_ne_zero.mpr ?_) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  intro h
  simpa using congrArg Complex.re h

/-- H₀ has outgoing coefficient (1-i)/√π. -/
def order : ℕ → ℝ → ℂ
  | 0 => fun r => prefactor * raw r
  | 1 => fun r => -(prefactor * rawD r)
  | n+2 => fun r => 2 * ((n+1 : ℕ) : ℂ) / (r : ℂ) * order (n+1) r - order n r

theorem order_zero (r : ℝ) : order 0 r = prefactor * raw r := rfl
theorem order_one (r : ℝ) : order 1 r = -(prefactor * rawD r) := rfl

theorem order_recurrence (n : ℕ) (r : ℝ) :
    order (n+2) r = 2 * ((n+1 : ℕ) : ℂ) / (r : ℂ) * order (n+1) r - order n r :=
  congrFun (order.eq_3 n) r

def orderD (n : ℕ) (r : ℝ) : ℂ :=
  (n : ℂ) / (r : ℂ) * order n r - order (n+1) r


theorem orderD_succ (n : ℕ) (r : ℝ) :
    orderD (n+1) r = order n r - ((n+1 : ℕ) : ℂ) / (r : ℂ) * order (n+1) r := by
  rw [orderD, order_recurrence]
  ring

private theorem coeff_deriv (c : ℂ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t : ℝ => c / (t : ℂ)) (-c / (r : ℂ)^2) r := by
  have h := (hasDerivAt_const r c).div (hasDerivAt_id' r).ofReal_comp
    (Complex.ofReal_ne_zero.mpr hr.ne')
  simpa using! h

/-- Both derivative formulas are propagated by the same induction. -/
theorem order_ladder (n : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (order n) (orderD n r) r ∧
    HasDerivAt (order (n+1)) (order n r - ((n+1 : ℕ) : ℂ) / (r : ℂ) * order (n+1) r) r := by
  have hr' := Complex.ofReal_ne_zero.mpr hr.ne'
  induction n with
  | zero =>
    constructor
    · simpa only [orderD, Nat.zero_add, Nat.cast_zero, zero_div, zero_mul, zero_sub, order_one,
        neg_neg] using! (raw_hasDerivAt hr).const_mul prefactor
    · have he : rawDD r = -(rawD r) / (r : ℂ) - raw r := by
        apply (mul_right_cancel₀ hr')
        rw [mul_comm (rawDD r), sub_mul, div_mul_cancel₀ _ hr']
        exact (eq_neg_of_add_eq_zero_left (by
          calc
            (r : ℂ) * rawDD r + (rawD r + r * raw r) = _ := (add_assoc _ _ _).symm
            _ = 0 := raw_ode hr)).trans (by ring)
      refine ((rawD_hasDerivAt hr).const_mul prefactor).neg.congr_deriv ?_
      rw [he, order_zero, order_one]
      push_cast
      ring
  | succ n ih =>
    constructor
    · rw [orderD_succ]
      exact ih.2
    · have h := ((coeff_deriv (2 * ((n+1 : ℕ) : ℂ)) hr).mul ih.2).sub ih.1
      change HasDerivAt (order (n+2))
        (order (n+1) r - ((n+2 : ℕ) : ℂ) / (r : ℂ) * order (n+2) r) r
      rw [order_recurrence]
      exact h.congr_deriv (by
        rw [orderD]
        push_cast
        field_simp [hr']
        ring)

theorem order_hasDerivAt (n : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (order n) (orderD n r) r := (order_ladder n hr).1

theorem orderD_hasDerivAt (n : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (orderD n)
      ((-1/r) • orderD n r - (1 - (n : ℝ)^2/r^2) • order n r) r := by
  have h := order_ladder n hr
  refine (((coeff_deriv (n : ℂ) hr).mul h.1).sub h.2).congr_deriv ?_
  simp only [orderD, Complex.real_smul]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
  ring


/-! ## Outgoing far coefficients, including their complex phases -/

def demod (f : ℝ → ℂ) (r : ℝ) : ℂ :=
  (Real.sqrt r : ℂ) * conj (wave r) * f r

theorem demod_norm (f : ℝ → ℂ) (r : ℝ) :
    ‖demod f r‖ = Real.sqrt r * ‖f r‖ := by
  rw [demod, norm_mul, norm_mul, Complex.norm_conj, wave_norm, mul_one,
    Complex.norm_of_nonneg (Real.sqrt_nonneg r)]

private theorem wave_unit (r : ℝ) : conj (wave r) * wave r = 1 := by
  rw [mul_comm, Complex.mul_conj, ← Complex.sq_norm, wave_norm, one_pow, Complex.ofReal_one]

private theorem raw_limit : Tendsto (demod raw) atTop (𝓝 (Real.sqrt π : ℂ)) := by
  have hg := (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop).const_div_atTop
    (Real.sqrt π / 8)
  simp only [id_eq] at hg
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hg
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hs := Real.sqrt_pos.mpr hr
  let d : ℂ := (Real.sqrt r : ℂ) * conj (wave r)
  have hmain : (Real.sqrt π : ℂ) = d * (wave r * ((Real.sqrt π / Real.sqrt r : ℝ) : ℂ)) := by
    unfold d
    rw [Complex.ofReal_div, mul_assoc, ← mul_assoc (conj (wave r)), wave_unit, one_mul]
    exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hs.ne')).symm
  change ‖d * raw r - (Real.sqrt π : ℂ)‖ ≤ _
  rw [hmain, ← mul_sub, norm_mul]
  have hd : ‖d‖ = Real.sqrt r := by
    unfold d
    rw [norm_mul, Complex.norm_of_nonneg hs.le, Complex.norm_conj, wave_norm, mul_one]
  rw [hd]
  refine (mul_le_mul_of_nonneg_left (raw_far hr) hs.le).trans_eq ?_
  field_simp

private theorem rawD_limit :
    Tendsto (demod rawD) atTop (𝓝 (I * (Real.sqrt π : ℂ))) := by
  have hg := (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop).const_div_atTop
    (Real.sqrt π / 2)
  simp only [id_eq] at hg
  have he : Tendsto (fun r => demod rawD r - I * demod raw r) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hg
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hs := Real.sqrt_pos.mpr hr
    rw [sub_zero, demod, demod, mul_left_comm I, ← mul_sub, norm_mul, norm_mul,
      Complex.norm_of_nonneg hs.le, Complex.norm_conj, wave_norm, mul_one]
    refine (mul_le_mul_of_nonneg_left (raw_radiation hr) hs.le).trans_eq ?_
    field_simp
  simpa only [sub_add_cancel, zero_add] using he.add (raw_limit.const_mul I)

def farCoeff (n : ℕ) : ℂ := (-I)^n * prefactor * (Real.sqrt π : ℂ)

private theorem farCoeff_step (n : ℕ) :
    farCoeff (n+2) = -farCoeff n := by
  unfold farCoeff
  rw [pow_add, neg_sq, Complex.I_sq]
  ring

theorem farCoeff_norm (n : ℕ) : ‖farCoeff n‖ = Real.sqrt (2 / π) := by
  have h : ‖1 - I‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg (1 - I)), Complex.sq_norm, Complex.normSq_apply]
    norm_num
  rw [farCoeff, prefactor, norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow,
    one_mul, norm_div, h, Complex.norm_of_nonneg Real.pi_pos.le,
    Complex.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_div (by positivity)]
  have hp := Real.sqrt_pos.mpr Real.pi_pos
  field_simp
  rw [Real.sq_sqrt Real.pi_pos.le]

private theorem tendsto_ratio (x : ℝ) :
    Tendsto (fun r : ℝ => (x : ℂ) / (r : ℂ)) atTop (𝓝 0) := by
  simpa only [Complex.ofReal_div, Complex.ofReal_zero, id_eq] using
    ((tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop).const_div_atTop x).ofReal

theorem order_far (n : ℕ) : Tendsto (demod (order n)) atTop (𝓝 (farCoeff n)) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    have h := raw_limit.const_mul prefactor
    rw [farCoeff, pow_zero, one_mul]
    refine h.congr' (Eventually.of_forall fun r => ?_)
    unfold demod
    rw [order_zero]
    ring
  | one =>
    have h := rawD_limit.const_mul (-prefactor)
    rw [show farCoeff 1 = -prefactor * (I * (Real.sqrt π : ℂ)) by
      rw [farCoeff, pow_one]; ring]
    refine h.congr' (Eventually.of_forall fun r => ?_)
    unfold demod
    rw [order_one]
    ring
  | more n ih0 ih1 =>
    have h := ((tendsto_ratio (2 * ((n+1 : ℕ) : ℝ))).mul ih1).sub ih0
    rw [zero_mul, zero_sub, ← farCoeff_step] at h
    refine h.congr' (Eventually.of_forall fun r => ?_)
    unfold demod
    rw [order_recurrence]
    push_cast
    ring

theorem orderD_far (n : ℕ) :
    Tendsto (demod (orderD n)) atTop (𝓝 (I * farCoeff n)) := by
  have h := ((tendsto_ratio n).mul (order_far n)).sub (order_far (n+1))
  rw [zero_mul, zero_sub, show -farCoeff (n+1) = I * farCoeff n by
    unfold farCoeff; rw [pow_succ]; ring] at h
  refine h.congr' (Eventually.of_forall fun r => ?_)
  unfold demod orderD
  push_cast
  ring

theorem outgoingBessel (n : ℕ) : Nicholson.OutgoingBessel n (order n) (orderD n) where
  first _ hr := order_hasDerivAt n hr
  second _ hr := orderD_hasDerivAt n hr
  amplitude := by simpa only [demod_norm, farCoeff_norm] using (order_far n).norm
  outgoing := by
    have h := (orderD_far n).sub ((order_far n).const_mul I)
    rw [sub_self] at h
    have hq : Tendsto (demod (fun r => orderD n r - I * order n r)) atTop (𝓝 0) := by
      refine h.congr' (Eventually.of_forall fun r => ?_)
      unfold demod
      ring
    simpa only [demod_norm, norm_zero] using hq.norm


/-! ## Discrete Wronskian and its zero-order normalization -/

theorem wr_constant_ne : prefactor * beta ≠ 0 := mul_ne_zero prefactor_ne beta_ne

/-- The adjacent-order determinant is constant in both variables. Its value
comes entirely from the already evaluated zero-order radial Wronskian. -/
theorem adjacent_wr {J : ℕ → ℝ → ℝ} (h0 : J 0 = besselJ0) (h1 : J 1 = besselJ1)
    (hj : ∀ n : ℕ, ∀ {r : ℝ}, r ≠ 0 →
      J (n+2) r = (2 * ((n : ℝ)+1) / r) * J (n+1) r - J n r)
    (n : ℕ) {r : ℝ} (hr : 0 < r) :
    (r : ℂ) * ((J (n+1) r : ℂ) * order n r - (J n r : ℂ) * order (n+1) r) =
      prefactor * beta := by
  induction n with
  | zero =>
    rw [Nat.zero_add, h0, h1, order_zero, order_one, ← regularWr_eq hr]
    unfold regularWr flux
    push_cast
    ring
  | succ n ih =>
    rw [hj n hr.ne', order_recurrence, ← ih]
    push_cast
    ring

theorem order_first_at_zero {r : ℝ} (hr : 0 < r) (hz : besselJ1 r = 0) :
    ((r : ℂ) * ((deriv besselJ1 r : ℝ) : ℂ)) * order 1 r = -(prefactor * beta) := by
  rw [deriv_besselJ1 hr.ne', hz, zero_div, sub_zero, order_one, ← regularWr_eq hr]
  unfold regularWr flux
  rw [hz, mul_zero, Complex.ofReal_zero, zero_mul, add_zero]
  ring

/-- The order-one quotient at any two positive roots is real. -/
theorem order_first_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hja : besselJ1 a = 0) (hjb : besselJ1 b = 0) :
    order 1 b / order 1 a = (((a * deriv besselJ1 a / deriv besselJ1 b) / b : ℝ) : ℂ) := by
  have ha' := order_first_at_zero ha hja
  have hb' := order_first_at_zero hb hjb
  have hn := neg_ne_zero.mpr wr_constant_ne
  have hua := right_ne_zero_of_mul (ha'.trans_ne hn)
  have hvb := left_ne_zero_of_mul (hb'.trans_ne hn)
  rw [Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_mul, div_div,
    mul_comm ((deriv besselJ1 b : ℝ) : ℂ), div_eq_div_iff hua hvb, mul_comm (order 1 b)]
  exact hb'.trans ha'.symm

theorem nicholsonFormula : NicholsonFormula (macdonaldMoment 0) order :=
  Nicholson.formula_of_outgoing outgoingBessel


/-! ## Fixed-radius, large-order limit

Write aₙ=(r/2)ⁿ/n!, jₙ=Jₙ/aₙ and uₙ=r aₙ Hₙ₊₁. The Wronskian gives
jₙ₊₁ uₙ₊₁ = (aₙ₊₂/aₙ) jₙ₊₂ uₙ - prefactor β.
No asymptotic for the irregular solution is assumed.
-/

/-- A small multiplier suppresses the entire earlier history of a sequence. -/
private theorem affine_limit {u p q : ℕ → ℂ} {z : ℂ}
    (hp : Tendsto p atTop (𝓝 0)) (hq : Tendsto q atTop (𝓝 z))
    (h : ∀ᶠ n in atTop, u (n+1) = p n * u n + q n) :
    Tendsto u atTop (𝓝 z) := by
  obtain ⟨M,hM⟩ := hq.norm.bddAbove_range
  have hp' : ∀ᶠ n in atTop, ‖p n‖ < 1/2 := hp.norm.eventually_lt_const (by simp)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.and hp')
  let A := max ‖u N‖ (2*M)
  have hu : ∀ n ≥ N, ‖u n‖ ≤ A := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_max_left _ _
    | succ n hn ih =>
      obtain ⟨hr,hp''⟩ := hN n hn
      rw [hr]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      have hq' : ‖q n‖ ≤ M := hM (Set.mem_range_self n)
      have ht := mul_le_mul hp''.le ih (norm_nonneg _) (by positivity)
      have hm : 2*M ≤ A := le_max_right _ _
      linarith only [ht,hq',hm]
  have hpu : Tendsto (fun n => p n * u n) atTop (𝓝 0) := by
    have hg := hp.norm.mul_const A
    rw [norm_zero, zero_mul] at hg
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hg
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [sub_zero, norm_mul]
    exact mul_le_mul_of_nonneg_left (hu n hn) (norm_nonneg _)
  have hlim := hpu.add hq
  rw [zero_add] at hlim
  exact (tendsto_add_atTop_iff_nat 1).mp (hlim.congr' (h.mono fun _ he => he.symm))

private theorem scaled_limit {u j a : ℕ → ℂ} {c : ℂ}
    (hj : Tendsto j atTop (𝓝 1)) (ha : Tendsto a atTop (𝓝 0))
    (h : ∀ n, j (n+1) * u (n+1) = j (n+2) * a n * u n - c) :
    Tendsto u atTop (𝓝 (-c)) := by
  have h1 : Tendsto (fun n => j (n+1)) atTop (𝓝 1) := hj.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n => j (n+2)) atTop (𝓝 1) := hj.comp (tendsto_add_atTop_nat 2)
  have hp := (h2.mul ha).div h1 one_ne_zero
  have hq := (tendsto_const_nhds (x := -c)).div h1 one_ne_zero
  rw [mul_zero, zero_div] at hp
  rw [div_one] at hq
  apply affine_limit hp hq
  filter_upwards [h1.eventually_ne one_ne_zero] with n hn
  rw [show u (n+1) = (j (n+2) * a n * u n - c) / j (n+1) from
    (eq_div_iff hn).mpr (by rw [mul_comm, h])]
  simp only [Pi.div_apply]
  ring

def seriesScale (r : ℝ) (n : ℕ) : ℝ := (r/2)^n / (n.factorial : ℝ)

def scaledOrder (r : ℝ) (n : ℕ) : ℂ :=
  (r : ℂ) * (seriesScale r n : ℂ) * order (n+1) r

private def ratio (r : ℝ) (n : ℕ) : ℝ := (r/2) / ((n+1 : ℕ) : ℝ)

private theorem seriesScale_pos {r : ℝ} (hr : 0 < r) (n : ℕ) :
    0 < seriesScale r n := by
  have hf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  exact div_pos (pow_pos (half_pos hr) _) hf

private theorem seriesScale_succ (r : ℝ) (n : ℕ) :
    seriesScale r (n+1) = ratio r n * seriesScale r n := by
  unfold seriesScale ratio
  rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, div_mul_div_comm, mul_comm ((r/2)^n)]

private theorem ratio_limit (r : ℝ) : Tendsto (ratio r) atTop (𝓝 0) :=
  ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)).const_div_atTop (r/2)

theorem scaledOrder_limit {r : ℝ} (hr : 0 < r) {J : ℕ → ℝ → ℝ}
    (h0 : J 0 = besselJ0) (h1 : J 1 = besselJ1)
    (hj : ∀ n : ℕ, ∀ {x : ℝ}, x ≠ 0 →
      J (n+2) x = (2 * ((n : ℝ)+1) / x) * J (n+1) x - J n x)
    (hl : Tendsto (fun n => J n r / seriesScale r n) atTop (𝓝 1)) :
    Tendsto (scaledOrder r) atTop (𝓝 (-(prefactor * beta))) := by
  have hJ := hl.ofReal
  rw [Complex.ofReal_one] at hJ
  have hq := ((ratio_limit r).mul ((ratio_limit r).comp (tendsto_add_atTop_nat 1))).ofReal
  rw [zero_mul, Complex.ofReal_zero] at hq
  apply scaled_limit hJ hq
  intro n
  have hh : seriesScale r (n+2) = (ratio r n * ratio r (n+1)) * seriesScale r n := by
    rw [seriesScale_succ r (n+1), seriesScale_succ r n]
    ring
  have he (k : ℕ) :
      ((J k r / seriesScale r k : ℝ) : ℂ) * (seriesScale r k : ℂ) = (J k r : ℂ) := by
    rw [← Complex.ofReal_mul, div_mul_cancel₀ _ (seriesScale_pos hr k).ne']
  rw [← adjacent_wr h0 h1 hj (n+1) hr]
  unfold scaledOrder
  change ((J (n+1) r / seriesScale r (n+1) : ℝ) : ℂ) *
      ((r : ℂ) * (seriesScale r (n+1) : ℂ) * order (n+2) r) =
    ((J (n+2) r / seriesScale r (n+2) : ℝ) : ℂ) *
      ((ratio r n * ratio r (n+1) : ℝ) : ℂ) *
      ((r : ℂ) * (seriesScale r n : ℂ) * order (n+1) r) -
      r * ((J (n+2) r : ℂ) * order (n+1) r - (J (n+1) r : ℂ) * order (n+2) r)
  have h2 := he (n+2)
  rw [hh, Complex.ofReal_mul] at h2
  rw [hh, ← he (n+1), ← h2]
  ring


/-! ## Instantiation with the angular integrals defining the regular modes -/

theorem regular_wr (n : ℕ) {r : ℝ} (hr : 0 < r) :
    (r : ℂ) * ((besselJ (n+1) r : ℂ) * order n r -
      (besselJ n r : ℂ) * order (n+1) r) = prefactor * beta :=
  adjacent_wr besselJ_zero_eq besselJ_one_eq besselJ_rec n hr

theorem radial_wr (n : ℕ) {r : ℝ} (hr : 0 < r) :
    (r : ℂ) * ((besselJ n r : ℂ) * orderD n r -
      ((deriv (besselJ n) r : ℝ) : ℂ) * order n r) = prefactor * beta := by
  rw [deriv_besselJ n hr.ne', orderD, ← regular_wr n hr]
  push_cast
  ring

theorem large_order {r : ℝ} (hr : 0 < r) :
    Tendsto (scaledOrder r) atTop (𝓝 (-(prefactor * beta))) :=
  scaledOrder_limit hr besselJ_zero_eq besselJ_one_eq besselJ_rec (besselJ_ratio_tendsto hr)

private theorem scale_relation {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    b * seriesScale b n = ModeBlock.scale (Real.log (b/a)) (n+1) * (a * seriesScale a n) := by
  rw [ModeBlock.scale, Real.exp_nat_mul, Real.exp_log (div_pos hb ha), pow_succ]
  unfold seriesScale
  simp only [div_pow]
  field_simp

theorem large_order_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun n => (ModeBlock.scale (Real.log (b/a)) n : ℂ) *
      (order n b / order n a)) atTop (𝓝 1) := by
  have hw := neg_ne_zero.mpr wr_constant_ne
  have h := (large_order hb).div (large_order ha) hw
  rw [div_self hw] at h
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine h.congr' (Eventually.of_forall ?_)
  intro n
  have hn := Complex.ofReal_ne_zero.mpr (mul_pos ha (seriesScale_pos ha n)).ne'
  simp only [Pi.div_apply, scaledOrder]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, scale_relation ha hb,
    Complex.ofReal_mul, mul_assoc, mul_div_assoc, mul_div_mul_left _ _ hn]

theorem scaledLimit {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ModeBlock.ScaledLimit (Real.log (b/a)) (fun n => order n b / order n a) :=
  ModeBlock.scaledLimit_of_complex (large_order_ratio ha hb)

/-- All six scalar and sequence inputs to the Banach isomorphism are now
proved for the concrete outgoing solution and the selected two roots. -/
theorem first_two_transfer :
    ModeBanach.Transfer (Real.log (besselJ1Second / besselJ1First)) besselJ1Second
      (besselJ1First * deriv besselJ1 besselJ1First / deriv besselJ1 besselJ1Second)
      (fun n => order n besselJ1Second / order n besselJ1First) := by
  obtain ⟨ha,hab,hja,hjb,_⟩ := besselJ1_first_two
  exact ModeBanach.Transfer.ofNicholson ha hab nicholsonFormula
    (scaledLimit ha (ha.trans hab)) (order_first_ratio ha (ha.trans hab) hja hjb)

def firstTwoShape : ModeBanach.Space ≃L[ℝ] ModeBanach.Space :=
  ModeBanach.shape first_two_transfer


/-! ## Comparison with the logarithmically normalized layer kernel -/

theorem order_zero_kernel (r : ℝ) : order 0 r = (prefactor * beta) * hankel0 r := by
  rw [order_zero, hankel0, mul_assoc, mul_div_cancel₀ _ beta_ne]

theorem order_one_kernel (r : ℝ) : order 1 r = -(prefactor * beta * hankel0D r) := by
  rw [order_one, hankel0D, mul_assoc, mul_div_cancel₀ _ beta_ne]

theorem farCoeff_eq (n : ℕ) :
    farCoeff n = (-I)^n * ((1 - I) / (Real.sqrt π : ℂ)) := by
  unfold farCoeff prefactor
  have hp := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hs := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have he : (Real.sqrt π : ℂ)^2 = (Real.pi : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  field_simp [hp,hs]
  rw [he]


/-! ## Large-order remainder of the Dirichlet-to-Neumann symbol -/

private theorem adjacent_scaled {r : ℝ} (hr : 0 < r) (n : ℕ) :
    order (n+1) r / order (n+2) r =
      (ratio r n : ℂ) * (scaledOrder r n / scaledOrder r (n+1)) := by
  have hs := Complex.ofReal_ne_zero.mpr (seriesScale_pos hr n).ne'
  have ht := Complex.ofReal_ne_zero.mpr
    (show ratio r n ≠ 0 by unfold ratio; positivity)
  have hx := Complex.ofReal_ne_zero.mpr hr.ne'
  have hn := nicholsonFormula.ne_zero (n+2) hr
  unfold scaledOrder
  rw [seriesScale_succ, Complex.ofReal_mul]
  field_simp

private theorem scaled_adjacent_limit {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n => scaledOrder r n / scaledOrder r (n+1)) atTop (𝓝 1) := by
  have h := large_order hr
  have hn := neg_ne_zero.mpr wr_constant_ne
  have hh := h.div (h.comp (tendsto_add_atTop_nat 1)) hn
  rw [div_self hn] at hh
  exact hh

theorem adjacent_limit {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n => order n r / order (n+1) r) atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have h := (ratio_limit r).ofReal.mul (scaled_adjacent_limit hr)
  rw [Complex.ofReal_zero, zero_mul] at h
  exact h.congr' (Eventually.of_forall fun n => (adjacent_scaled hr n).symm)

theorem adjacent_leading {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => (n : ℂ) * (order n r / order (n+1) r))
      atTop (𝓝 ((r : ℂ) / 2)) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have h := (scaled_adjacent_limit hr).const_mul ((r : ℂ) / 2)
  rw [mul_one] at h
  refine h.congr' (Eventually.of_forall ?_)
  intro n
  dsimp only
  rw [adjacent_scaled hr n, ← mul_assoc]
  unfold ratio
  rw [Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_natCast,
    mul_div_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero n)]

theorem dtn_remainder {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => orderD n r / order n r + (n : ℂ) / r)
      atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine (adjacent_limit hr).congr' (Eventually.of_forall ?_)
  intro n
  dsimp only
  rw [orderD_succ, sub_div, mul_div_cancel_right₀ _ (nicholsonFormula.ne_zero _ hr),
    sub_add_cancel]

theorem dtn_leading {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => ((n : ℂ) - 1) * (orderD n r / order n r + (n : ℂ) / r))
      atTop (𝓝 ((r : ℂ) / 2)) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine (adjacent_leading hr).congr' (Eventually.of_forall ?_)
  intro n
  dsimp only
  rw [orderD_succ, sub_div, mul_div_cancel_right₀ _ (nicholsonFormula.ne_zero _ hr),
    sub_add_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]


/-! ## Bounds on a full compact radial interval -/

private def gain (r : ℝ) (n : ℕ) : ℝ :=
  (r^2 / 4) / (((n+1 : ℕ) : ℝ) * ((n+2 : ℕ) : ℝ))

private def cumulative (r : ℝ) (n : ℕ) : ℝ :=
  r^2 / 4 * (1 - 1 / ((n+1 : ℕ) : ℝ))

private theorem cumulative_step (r : ℝ) (n : ℕ) :
    cumulative r (n+1) = cumulative r n + gain r n := by
  unfold cumulative gain
  push_cast
  field_simp
  ring

private theorem scaled_recurrence {r : ℝ} (hr : 0 < r) (n : ℕ) :
    scaledOrder r (n+2) = scaledOrder r (n+1) - (gain r n : ℂ) * scaledOrder r n := by
  have hx := Complex.ofReal_ne_zero.mpr hr.ne'
  have h₁ : ((n+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h₂ : ((n+2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n+1)
  unfold scaledOrder
  rw [order_recurrence (n+1), seriesScale_succ r (n+1), seriesScale_succ r n]
  unfold ratio gain
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_pow, Complex.ofReal_ofNat]
  field_simp [h₁,h₂,hx]
  ring

theorem order_norm_antitone (n : ℕ) {a r : ℝ} (ha : 0 < a) (har : a ≤ r) :
    ‖order n r‖ ≤ ‖order n a‖ := by
  rcases har.eq_or_lt with h | h
  · exact h ▸ le_rfl
  · have hh := nicholsonFormula.norm_ratio_lt_one ha h n
    rw [norm_div, div_lt_one (norm_pos_iff.mpr (nicholsonFormula.ne_zero n ha))] at hh
    exact hh.le

/-- Bound the normalized recurrence by a product whose logarithm
telescopes. Both starting orders are bounded by radial monotonicity. -/
theorem scaledOrder_bound {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ M : ℝ, 0 < M ∧ ∀ r ∈ Set.Icc a b, ∀ n : ℕ, ‖scaledOrder r n‖ ≤ M := by
  have hb := ha.trans_le hab
  let A := 1 + max (b * ‖order 1 a‖) (b * (b/2) * ‖order 2 a‖)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A * Real.exp (b^2/4), mul_pos hA (Real.exp_pos _), ?_⟩
  intro r hr n
  have hp := ha.trans_le hr.1
  have hu := hr.2
  have hind (m : ℕ) : ‖scaledOrder r m‖ ≤ A * Real.exp (cumulative r m) ∧
      ‖scaledOrder r (m+1)‖ ≤ A * Real.exp (cumulative r m) := by
    induction m with
    | zero =>
      have h₀ := mul_le_mul hu (order_norm_antitone 1 ha hr.1) (norm_nonneg _) hb.le
      have h₁ := mul_le_mul (mul_le_mul hu (div_le_div_of_nonneg_right hu zero_le_two)
        (half_pos hp).le hb.le) (order_norm_antitone 2 ha hr.1) (norm_nonneg _)
        (mul_pos hb (half_pos hb)).le
      have hzero : seriesScale r 0 = 1 := by simp [seriesScale]
      have hone : seriesScale r 1 = r/2 := by simp [seriesScale]
      rw [show cumulative r 0 = 0 by simp [cumulative], Real.exp_zero, mul_one]
      simp only [scaledOrder, Nat.zero_add, norm_mul, hzero, hone, Complex.norm_of_nonneg hp.le,
        Complex.ofReal_one, mul_one, Complex.norm_of_nonneg (half_pos hp).le]
      exact ⟨(h₀.trans (le_max_left _ _)).trans (le_add_of_nonneg_left zero_le_one),
             (h₁.trans (le_max_right _ _)).trans (le_add_of_nonneg_left zero_le_one)⟩
    | succ m ih =>
      have hd : 0 ≤ gain r m := by unfold gain; positivity
      have hstep : A * Real.exp (cumulative r m) +
          gain r m * (A * Real.exp (cumulative r m)) ≤ A * Real.exp (cumulative r (m+1)) := by
        rw [cumulative_step, Real.exp_add]
        have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (gain r m))
          (mul_pos hA (Real.exp_pos (cumulative r m))).le
        linarith only [h]
      refine ⟨ih.2.trans ((le_add_of_nonneg_right (by positivity)).trans hstep), ?_⟩
      rw [scaled_recurrence hp m]
      refine (norm_sub_le _ _).trans (le_trans ?_ hstep)
      rw [norm_mul, Complex.norm_of_nonneg hd]
      exact add_le_add ih.2 (mul_le_mul_of_nonneg_left ih.1 hd)
  refine (hind n).1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA.le)
  exact (mul_le_of_le_one_right (by positivity : 0 ≤ r^2 / 4)
    (sub_le_self _ (by positivity : 0 ≤ 1 / ((n+1 : ℕ) : ℝ)))).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hp.le hu 2) (by positivity))


theorem scaledOrder_lower {a : ℝ} (ha : 0 < a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n, δ ≤ ‖scaledOrder a n‖ := by
  refine ModeBlock.uniform_lower ?_ (large_order ha).norm
    (norm_pos_iff.mpr (neg_ne_zero.mpr wr_constant_ne))
  intro n
  exact norm_pos_iff.mpr (mul_ne_zero
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne')
      (Complex.ofReal_ne_zero.mpr (seriesScale_pos ha n).ne'))
    (nicholsonFormula.ne_zero _ ha))

theorem order_uniform {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ∈ Set.Icc a b, ∀ n : ℕ,
      ‖order n r / order n a‖ ≤ C * (a/r)^n := by
  obtain ⟨M,hM,hu⟩ := scaledOrder_bound ha hab
  obtain ⟨δ,hδ,hl⟩ := scaledOrder_lower ha
  refine ⟨max 1 (M/δ), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro r hr n
  have hp := ha.trans_le hr.1
  cases n with
  | zero =>
    rw [pow_zero, mul_one, norm_div]
    exact (div_le_one (norm_pos_iff.mpr (nicholsonFormula.ne_zero 0 ha))).mpr
      (order_norm_antitone 0 ha hr.1) |>.trans (le_max_left _ _)
  | succ n =>
    have hq : ‖scaledOrder r n / scaledOrder a n‖ ≤ M/δ := by
      rw [norm_div]
      exact div_le_div₀ hM.le (hu r hr n) hδ (hl n)
    have hn := Complex.ofReal_ne_zero.mpr (mul_pos ha (seriesScale_pos ha n)).ne'
    rw [scaledOrder, scaledOrder, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      scale_relation ha hp, Complex.ofReal_mul, mul_assoc, mul_div_assoc,
      mul_div_mul_left _ _ hn, norm_mul, Complex.norm_of_nonneg (ModeBlock.scale_pos _ _).le,
      ModeBlock.scale, Real.exp_nat_mul, Real.exp_log (div_pos hp ha)] at hq
    rw [← inv_div r a, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos (div_pos hp ha) _),
      mul_comm]
    exact hq.trans (le_max_right _ _)

/-- Uniform control of the exterior circular continuation and its first derivative. -/
theorem orderD_uniform {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ∈ Set.Icc a b, ∀ n : ℕ,
      ‖orderD n r / order n a‖ ≤ C * (1+n) * (a/r)^n := by
  obtain ⟨M,hM,hu⟩ := order_uniform ha hab
  obtain ⟨A,hA,hq⟩ := ModeBlock.uniform_upper (adjacent_limit ha).norm
  let B := A * b / a + 1/a + ‖order 1 a / order 0 a‖
  have hb := ha.trans_le hab
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B * M, mul_pos hB hM, ?_⟩
  intro r hr n
  have hp := ha.trans_le hr.1
  cases n with
  | zero =>
    have he : orderD 0 r = -order 1 r := by simp [orderD]
    rw [he, neg_div, norm_neg, pow_zero, mul_one, Nat.cast_zero, add_zero, mul_one,
      norm_div]
    have lower : 1 ≤ M := by
      have h := hu a (Set.left_mem_Icc.mpr hab) 0
      simpa [div_self (nicholsonFormula.ne_zero 0 ha)] using h
    exact (div_le_div_of_nonneg_right (order_norm_antitone 1 ha hr.1) (norm_nonneg _)).trans
      ((show ‖order 1 a‖ / ‖order 0 a‖ ≤ B by
        unfold B; rw [norm_div]; exact le_add_of_nonneg_left (by positivity)).trans
      (le_mul_of_one_le_right hB.le lower))
  | succ n =>
    have ha' := nicholsonFormula.ne_zero n ha
    have ht : ‖order n r / order (n+1) a‖ ≤ M * (a/r)^n * A := by
      have hqq := mul_le_mul (hu r hr n) (hq n) (norm_nonneg _) (by positivity)
      rw [← norm_mul, div_mul_div_cancel₀ ha'] at hqq
      exact hqq
    have hs : ‖((n+1 : ℕ) : ℂ) / (r : ℂ)‖ ≤ ((n+1 : ℕ) : ℝ) / a := by
      rw [norm_div, Complex.norm_natCast, Complex.norm_of_nonneg hp.le]
      exact div_le_div_of_nonneg_left (by positivity) ha hr.1
    rw [orderD_succ, sub_div, mul_div_assoc]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have ht' := mul_le_mul hs (hu r hr (n+1)) (norm_nonneg _) (by positivity)
    refine (add_le_add ht ht').trans ?_
    have hm : A * r / a + ((n+1 : ℕ) : ℝ) / a ≤ B * (1 + ((n+1 : ℕ) : ℝ)) := by
      have h₁ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr.2 hA.le) ha.le
      have h₂ : 1 / a ≤ B := by
        unfold B
        exact ((le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right
          (norm_nonneg _)))
      have h₃ := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (n+1))
      have h₄ : A * b / a ≤ B := by unfold B; exact
        (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (norm_nonneg _))
      rw [← mul_div_assoc, mul_one] at h₃
      rw [mul_add, mul_one, mul_comm B]
      exact add_le_add (h₁.trans h₄) h₃
    convert mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ M * (a/r)^(n+1)) using 1
    · rw [pow_succ]
      field_simp
    · ring


theorem wr_constant_eq : prefactor * beta = hankelLogFactor := by
  rw [prefactor, ← physicalScale_eq, div_mul_cancel₀ _ beta_ne]

theorem order_zero_physical : order 0 = physicalH0 := by
  funext r
  rw [order_zero_kernel, wr_constant_eq, physicalH0]

theorem order_one_physical (r : ℝ) : order 1 r = -physicalH0D r := by
  rw [order_one_kernel, wr_constant_eq, physicalH0D]

theorem farCoeff_physical (n : ℕ) : farCoeff n = (-I)^n * physicalGamma := by
  rw [farCoeff_eq, physicalGamma_eq]

end FPW.Hankel

