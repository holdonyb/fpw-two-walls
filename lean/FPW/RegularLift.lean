import FPW.RegularInput
import FPW.RegularSeriesShape
import Mathlib.Analysis.Analytic.Constructions

/-!
# Lifting the regular Fourier–Bessel series into a Banach algebra

The entire series in the squared radius acts diagonally on a bounded
sequence. Summation of the geometric powers of the two complex axes
uses the inverse of a weighted shift. Geometric decay of powers suffices
at the expansion point, even if its algebra norm exceeds one.
-/

noncomputable section
namespace FPW.RegularLift
open Filter Set BoundedContinuousFunction FormalMultilinearSeries
open RegularInput RegularSeriesShape
open scoped Topology ENNReal NNReal Nat

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]

abbrev W (A : Type*) [NormedCommRing A] := ℕ →ᵇ A

def Decays (x : A) : Prop := ∃ C δ : ℝ, 0 ≤ δ ∧ δ < 1 ∧ ∀ n : ℕ, ‖x ^ n‖ ≤ C * δ ^ n

omit [NormedAlgebra ℂ A] in
theorem decays_of_norm_lt_one {x : A} (hx : ‖x‖ < 1) : Decays x := by
  refine ⟨max 1 ‖(1 : A)‖, ‖x‖, norm_nonneg _, hx, fun n => ?_⟩
  cases n with
  | zero => simp
  | succ n =>
    exact (norm_pow_le' x (Nat.succ_pos n)).trans
      (le_mul_of_one_le_left (by positivity) (le_max_left _ _))

def package (f : ℕ → A) {C : ℝ} (h : ∀ n, ‖f n‖ ≤ C) : W A :=
  mkOfBound ⟨f, continuous_of_discreteTopology⟩ (C + C)
    fun i j => (dist_le_norm_add_norm (f i) (f j)).trans (add_le_add (h i) (h j))

omit [NormedAlgebra ℂ A] in
theorem package_apply (f : ℕ → A) {C : ℝ} (h : ∀ n, ‖f n‖ ≤ C) (n : ℕ) :
    package f h n = f n := rfl

def coeff (k m : ℕ) : ℂ := (d k m : ℂ)

theorem coeff_le (k m : ℕ) : ‖coeff k m‖ ≤ 1 / (m.factorial : ℝ) := by
  rw [coeff, Complex.norm_real]
  exact norm_d_le k m

/-! ## The diagonal part, entire in z -/

variable (ι : ℕ → ℤ)

def rowMap (m : ℕ) (a : A) : V →ₗ[ℂ] W A where
  toFun v := package (fun n => (v (ι n) * coeff (ι n).natAbs m) • a)
    (C := ‖v‖ * (1 / (m.factorial : ℝ)) * ‖a‖) (fun n => by
      rw [norm_smul, norm_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (v.norm_coe_le_norm _) (coeff_le _ _)
        (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
  map_add' v w := by
    apply BoundedContinuousFunction.ext
    intro n
    simp only [package_apply, BoundedContinuousFunction.add_apply, add_mul, add_smul]
  map_smul' z v := by
    apply BoundedContinuousFunction.ext
    intro n
    simp only [package_apply, BoundedContinuousFunction.smul_apply, smul_eq_mul,
      RingHom.id_apply, mul_assoc, mul_smul]

theorem rowMap_bound (m : ℕ) (a : A) (v : V) :
    ‖rowMap ι m a v‖ ≤ (1 / (m.factorial : ℝ) * ‖a‖) * ‖v‖ := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro n
  change ‖(v (ι n) * coeff (ι n).natAbs m) • a‖ ≤ _
  rw [norm_smul, norm_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (v.norm_coe_le_norm _) (coeff_le _ _)
    (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)).trans_eq ?_
  ring

def row (m : ℕ) (a : A) : V →L[ℂ] W A :=
  (rowMap ι m a).mkContinuous _ (rowMap_bound ι m a)

theorem row_apply (m : ℕ) (a : A) (v : V) (n : ℕ) :
    row ι m a v n = (v (ι n) * coeff (ι n).natAbs m) • a := rfl

def responseMap (m : ℕ) : A →ₗ[ℂ] V →L[ℂ] W A where
  toFun := row ι m
  map_add' a b := by
    ext v n
    simp only [row_apply, _root_.add_apply, BoundedContinuousFunction.add_apply, smul_add]
  map_smul' z a := by
    ext v n
    simp only [row_apply, RingHom.id_apply, _root_.smul_apply,
      BoundedContinuousFunction.smul_apply]
    exact smul_comm _ _ _

def response (m : ℕ) : A →L[ℂ] V →L[ℂ] W A :=
  (responseMap ι m).mkContinuous (1 / (m.factorial : ℝ))
    (fun a => ContinuousLinearMap.opNorm_le_bound _ (by positivity) (rowMap_bound ι m a))

theorem response_norm (m : ℕ) :
    ‖(response ι m : A →L[ℂ] V →L[ℂ] W A)‖ ≤ 1 / (m.factorial : ℝ) :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) (rowMap_bound ι m a)

def diagonalSeries : FormalMultilinearSeries ℂ A (V →L[ℂ] W A) := fun m =>
  (response ι m).compContinuousMultilinearMap (ContinuousMultilinearMap.mkPiAlgebraFin ℂ m A)

theorem diagonalSeries_radius :
    FormalMultilinearSeries.radius (𝕜 := ℂ) (E := A) (F := V →L[ℂ] W A)
      (diagonalSeries (A := A) ι) = ⊤ := by
  apply radius_eq_top_of_summable_norm
  intro r
  refine .of_nonneg_of_le (fun n => by positivity)
    (fun n => ?_) ((Real.summable_pow_div_factorial (r : ℝ)).mul_left (max 1 ‖(1 : A)‖))
  have h := (ContinuousLinearMap.norm_compContinuousMultilinearMap_le
    (response ι n : A →L[ℂ] V →L[ℂ] W A)
    (ContinuousMultilinearMap.mkPiAlgebraFin ℂ n A)).trans
    (mul_le_mul (response_norm ι n) ContinuousMultilinearMap.norm_mkPiAlgebraFin_le
      (norm_nonneg _) (by positivity))
  exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (r : ℝ) ^ n)).trans_eq (by ring)

def diagonal (z : A) := (diagonalSeries ι).sum z

section
variable [CompleteSpace A]

theorem diagonal_analytic (z : A) : AnalyticAt ℂ (diagonal ι) z := by
  have h := FormalMultilinearSeries.analyticOnNhd (𝕜 := ℂ) (E := A) (F := V →L[ℂ] W A)
    (p := diagonalSeries (A := A) ι) z
    (by rw [diagonalSeries_radius]; simp)
  exact h

theorem diagonal_hasSum (z : A) (v : V) (n : ℕ) :
    HasSum (fun m => (v (ι n) * coeff (ι n).natAbs m) • z ^ m) (diagonal ι z v n) := by
  have h := FormalMultilinearSeries.hasSum (𝕜 := ℂ) (E := A) (F := V →L[ℂ] W A)
    (diagonalSeries (A := A) ι) (x := z)
    (by rw [diagonalSeries_radius]; simp)
  have he := (evalCLM ℂ n : W A →L[ℂ] A).hasSum ((ContinuousLinearMap.apply ℂ (W A) v).hasSum h)
  refine he.congr_fun fun m => ?_
  change _ = row ι m ((ContinuousMultilinearMap.mkPiAlgebraFin ℂ m A) (fun _ => z)) v n
  simp [row_apply]

end

/-! ## Geometric powers via the weighted shift -/

def shiftMap (x : A) : W A →ₗ[ℂ] W A where
  toFun w := package (fun n => x * w (n + 1))
    (C := ‖x‖ * ‖w‖) (fun n =>
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (w.norm_coe_le_norm _) (norm_nonneg _)))
  map_add' w v := by
    apply BoundedContinuousFunction.ext
    intro n
    simp only [package_apply, BoundedContinuousFunction.add_apply, mul_add]
  map_smul' z w := by
    apply BoundedContinuousFunction.ext
    intro n
    simp only [package_apply, BoundedContinuousFunction.smul_apply, RingHom.id_apply, mul_smul_comm]

theorem shiftMap_bound (x : A) (w : W A) : ‖shiftMap x w‖ ≤ ‖x‖ * ‖w‖ :=
  (BoundedContinuousFunction.norm_le (by positivity)).mpr fun n =>
    (norm_mul_le x (w (n + 1))).trans
      (mul_le_mul_of_nonneg_left (w.norm_coe_le_norm _) (norm_nonneg _))

def shiftLinear : A →ₗ[ℂ] W A →L[ℂ] W A where
  toFun x := (shiftMap x).mkContinuous _ (shiftMap_bound x)
  map_add' x y := by
    ext w n
    exact add_mul x y (w (n + 1))
  map_smul' z x := by
    ext w n
    exact smul_mul_assoc z x (w (n + 1))

def shift : A →L[ℂ] W A →L[ℂ] W A :=
  shiftLinear.mkContinuous 1 fun x => by
    rw [one_mul]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (shiftMap_bound x)

theorem shift_apply (x : A) (w : W A) (k : ℕ) : shift x w k = x * w (k + 1) := rfl

theorem shift_pow_apply (x : A) (n : ℕ) (w : W A) (k : ℕ) :
    (shift x ^ n) w k = x ^ n * w (k + n) := by
  induction n generalizing k with
  | zero => rw [pow_zero, one_apply_eq_self, pow_zero, one_mul, Nat.add_zero]
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, shift_apply, ih, pow_succ', mul_assoc,
      show k + 1 + n = k + (n + 1) by omega]

theorem shift_pow_norm (x : A) (n : ℕ) : ‖shift x ^ n‖ ≤ ‖x ^ n‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro w
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro k
  rw [shift_pow_apply]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (w.norm_coe_le_norm _) (norm_nonneg _))

section
variable [CompleteSpace A] {x : A}

theorem shift_summable (hx : Decays x) : Summable fun n : ℕ => shift x ^ n := by
  obtain ⟨C, δ, hd, hδ, h⟩ := hx
  exact .of_norm_bounded ((summable_geometric_of_lt_one hd hδ).mul_left C)
    fun n => (shift_pow_norm x n).trans (h n)

def shiftUnit (hx : Decays x) : (W A →L[ℂ] W A)ˣ where
  val := 1 - shift x
  inv := ∑' n : ℕ, shift x ^ n
  val_inv := (shift_summable hx).one_sub_mul_tsum_pow
  inv_val := (shift_summable hx).tsum_pow_mul_one_sub

theorem shift_hasSum (hx : Decays x) :
    HasSum (fun n : ℕ => shift x ^ n) (Ring.inverse (1 - shift x)) := by
  rw [(shift_summable hx).hasSum_iff]
  exact (Ring.inverse_unit (shiftUnit hx)).symm

def evaluate (x : A) : W A →L[ℂ] A :=
  (evalCLM ℂ 0 : W A →L[ℂ] A).comp (Ring.inverse (1 - shift x))

theorem evaluate_hasSum (hx : Decays x) (w : W A) :
    HasSum (fun n => x ^ n * w n) (evaluate x w) := by
  have h := (evalCLM ℂ 0 : W A →L[ℂ] A).hasSum
    ((ContinuousLinearMap.apply ℂ (W A) w).hasSum (shift_hasSum hx))
  refine h.congr_fun fun n => ?_
  change x ^ n * w n = (shift x ^ n) w 0
  rw [shift_pow_apply, Nat.zero_add]

theorem evaluate_analytic (hx : Decays x) : AnalyticAt ℂ evaluate x := by
  have hshift : AnalyticAt ℂ (fun y : A => shift y) x := by
    have hh := ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := A) (F := W A →L[ℂ] W A)
      (shift (A := A)) x
    exact hh
  have h : AnalyticAt ℂ (fun y : A => (1 : W A →L[ℂ] W A) - shift y) x :=
    analyticAt_const.sub hshift
  have hinv : AnalyticAt ℂ Ring.inverse (1 - shift x) := by
    have hi' := analyticAt_inverse (𝕜 := ℂ) (A := W A →L[ℂ] W A) (shiftUnit hx)
    exact hi'
  have hi := hinv.comp (x := x) (f := fun y : A => (1 : W A →L[ℂ] W A) - shift y) h
  exact ((ContinuousLinearMap.compL ℂ (W A) (W A) A (evalCLM ℂ 0)).analyticAt _).comp hi

end

/-! ## The positive and negative Fourier series -/

def block (x z : A) : V →L[ℂ] A := (evaluate x).comp (diagonal ι z)

def plus (x z : A) : V →L[ℂ] A := block (fun n => (n : ℤ)) x z

def minus (y z : A) : V →L[ℂ] A :=
  (ContinuousLinearMap.mul ℂ A y).comp (block (fun n => -((n + 1 : ℕ) : ℤ)) y z)

section
variable [CompleteSpace A] {x y : A}

theorem block_analytic (hx : Decays x) (z : A) :
    AnalyticAt ℂ (fun p : A × A => block ι p.1 p.2) (x,z) := by
  have hx' : AnalyticAt ℂ (fun p : A × A => evaluate p.1) (x,z) :=
    (evaluate_analytic hx).comp (x := (x,z)) (f := fun p : A × A => p.1)
      ((ContinuousLinearMap.fst ℂ A A).analyticAt _)
  have hz' : AnalyticAt ℂ (fun p : A × A => diagonal ι p.2) (x,z) :=
    (diagonal_analytic ι z).comp (x := (x,z)) (f := fun p : A × A => p.2)
      ((ContinuousLinearMap.snd ℂ A A).analyticAt _)
  exact ((ContinuousLinearMap.compL ℂ V (W A) A).analyticAt_bilinear _).comp (hx'.prod hz')

theorem plus_analytic (hx : Decays x) (z : A) :
    AnalyticAt ℂ (fun p : A × A => plus p.1 p.2) (x,z) :=
  block_analytic _ hx z

theorem minus_analytic (hy : Decays y) (z : A) :
    AnalyticAt ℂ (fun p : A × A => minus p.1 p.2) (y,z) := by
  have hm : AnalyticAt ℂ (fun p : A × A => ContinuousLinearMap.mul ℂ A p.1) (y,z) :=
    ((ContinuousLinearMap.mul ℂ A).analyticAt y).comp (x := (y,z)) (f := fun p : A × A => p.1)
      ((ContinuousLinearMap.fst ℂ A A).analyticAt _)
  exact ((ContinuousLinearMap.compL ℂ V A A).analyticAt_bilinear _).comp
    (hm.prod (block_analytic (fun n => -((n + 1 : ℕ) : ℤ)) hy z))

theorem block_inner (x z : A) (v : V) (n : ℕ) :
    HasSum (fun m => (v (ι n) * coeff (ι n).natAbs m) • (x * z ^ m))
      (x * diagonal ι z v n) := by
  refine ((diagonal_hasSum ι z v n).mul_left x).congr_fun fun m => ?_
  rw [mul_smul_comm]

theorem plus_hasSum (hx : Decays x) (z : A) (v : V) :
    HasSum (fun n : ℕ => ∑' m : ℕ,
      (v (n : ℤ) * (d n m : ℂ)) • (x ^ n * z ^ m)) (plus x z v) := by
  refine (evaluate_hasSum hx (diagonal (fun n => (n : ℤ)) z v)).congr_fun fun n => ?_
  simpa only [Int.natAbs_natCast, coeff] using
    (block_inner (fun n => (n : ℤ)) (x ^ n) z v n).tsum_eq

theorem minus_hasSum (hy : Decays y) (z : A) (v : V) :
    HasSum (fun n : ℕ => ∑' m : ℕ,
      (v (-((n + 1 : ℕ) : ℤ)) * (d (n + 1) m : ℂ)) • (y ^ (n + 1) * z ^ m))
      (minus y z v) := by
  let negIndex : ℕ → ℤ := fun n => -((n + 1 : ℕ) : ℤ)
  refine ((evaluate_hasSum hy (diagonal negIndex z v)).mul_left y).congr_fun fun n => ?_
  rw [← mul_assoc, ← pow_succ']
  simpa only [negIndex, Int.natAbs_neg, Int.natAbs_natCast, coeff] using
    (block_inner negIndex (y ^ (n + 1)) z v n).tsum_eq

end

/-! ## Uniform validity on a neighborhood of each expansion point -/

omit [NormedAlgebra ℂ A] in
theorem decays_of_power_bound {x : A} {N : ℕ} (hN : 0 < N)
    {q : ℝ} (hq : 0 < q) (hq' : q < 1) (hx : ‖x ^ N‖ ≤ q ^ N) : Decays x := by
  let C : ℝ := ∑ i ∈ Finset.range N, ‖x ^ i‖ / q ^ i
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C, q, hq.le, hq', fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < N
    · exact (div_le_iff₀ (by positivity)).mp (Finset.single_le_sum
        (f := fun i => ‖x ^ i‖ / q ^ i) (fun _ _ => by positivity) (Finset.mem_range.mpr hn))
    · have hk : n - N < n := by omega
      have he : n = (n - N) + N := by omega
      calc
        _ = ‖x ^ (n-N) * x ^ N‖ := by rw [← pow_add, ← he]
        _ ≤ C * q ^ (n-N) * q ^ N := (norm_mul_le _ _).trans
          (mul_le_mul (ih _ hk) hx (norm_nonneg _) (by positivity))
        _ = _ := by rw [mul_assoc, ← pow_add, ← he]

omit [NormedAlgebra ℂ A] in
theorem Decays.eventually {x : A} (hx : Decays x) : ∀ᶠ y in 𝓝 x, Decays y := by
  obtain ⟨C, δ, hd, hd', h⟩ := hx
  obtain ⟨q, hq, hq'⟩ := exists_between hd'
  have hq₀ := hd.trans_lt hq
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hd hq₀.le)
    ((div_lt_one hq₀).mpr hq)).const_mul C
  rw [mul_zero] at ht
  obtain ⟨N, hN, hlt⟩ := ((eventually_gt_atTop 0).and
    (ht.eventually (gt_mem_nhds zero_lt_one))).exists
  have hN' : ‖x ^ N‖ < q ^ N := by
    apply (h N).trans_lt
    rw [div_pow, ← mul_div_assoc, div_lt_one (by positivity)] at hlt
    exact hlt
  have hc : ContinuousAt (fun y : A => ‖y ^ N‖) x := by fun_prop
  filter_upwards [hc.eventually (gt_mem_nhds hN')] with y hy
  exact decays_of_power_bound hN hq₀ hq' hy.le

omit [NormedAlgebra ℂ A] in
theorem isOpen_decays : IsOpen {x : A | Decays x} :=
  isOpen_iff_mem_nhds.mpr fun _ hx => Decays.eventually hx


end FPW.RegularLift
