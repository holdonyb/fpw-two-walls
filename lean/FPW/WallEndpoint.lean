import FPW.StripInverse
import Mathlib.Analysis.Normed.Algebra.Spectrum

/-!
# The complex Sobolev algebra on either boundary of the real strip

The underlying coordinate space is exactly the Hilbert sequence space
`StripEndpoint`. A constant renormalization makes multiplication contractive.
-/

noncomputable section

open Set
open scoped ComplexConjugate

namespace FPW

def EndpointAlg (_q : ℕ) := StripEndpoint

namespace EndpointAlg

open StripPacked

variable {q : ℕ}

instance : NormedAddCommGroup (EndpointAlg q) :=
  inferInstanceAs (NormedAddCommGroup StripEndpoint)

instance : CompleteSpace (EndpointAlg q) :=
  inferInstanceAs (CompleteSpace StripEndpoint)

instance : NormedSpace ℂ (EndpointAlg q) :=
  inferInstanceAs (NormedSpace ℂ StripEndpoint)

instance : NormedSpace ℝ (EndpointAlg q) :=
  inferInstanceAs (NormedSpace ℝ StripEndpoint)

instance : IsScalarTower ℝ ℂ (EndpointAlg q) :=
  inferInstanceAs (IsScalarTower ℝ ℂ StripEndpoint)

def factor (q : ℕ) [NeZero q] : ℝ :=
  (strip_weighted_young q (NeZero.one_le : 1 ≤ q)).choose

theorem factor_pos (q : ℕ) [NeZero q] : 0 < factor q :=
  (strip_weighted_young q (NeZero.one_le : 1 ≤ q)).choose_spec.1

theorem endpoint_ext (q : ℕ) {U V : StripEndpoint}
    (h : ∀ n, endpoint q U n = endpoint q V n) : U = V := by
  apply lp.ext
  funext n
  have he := congrArg (fun z : ℂ => stripBracket n ^ q • z) (h n)
  simpa only [endpoint, smul_inv_smul₀ (pow_pos (stripBracket_pos' n) q).ne'] using he

theorem summable_endpoint (q : ℕ) [NeZero q] (U : StripEndpoint) :
    Summable (fun n => ‖endpoint q U n‖) :=
  strip_summable_of_weighted (NeZero.one_le : 1 ≤ q) (fun _ => norm_nonneg _) (endpoint_summable q U)

theorem summable_convolution (q : ℕ) [NeZero q] (U V : StripEndpoint) (n : ℤ) :
    Summable (fun k => endpoint q U k * endpoint q V (n - k)) := by
  apply Summable.of_norm
  simp only [norm_mul]
  exact strip_summable_convolution (a := fun k => ‖endpoint q U k‖)
    (b := fun k => ‖endpoint q V k‖) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (summable_endpoint q U) (summable_endpoint q V) n

private def convolution (q : ℕ) (U V : StripEndpoint) (n : ℤ) : ℂ :=
  ∑' k, endpoint q U k * endpoint q V (n - k)

private theorem convolution_bound (q : ℕ) [NeZero q] (U V : StripEndpoint) :
    Summable (fun n => (stripBracket n ^ q * ‖convolution q U V n‖) ^ 2) ∧
      Real.sqrt (∑' n, (stripBracket n ^ q * ‖convolution q U V n‖) ^ 2) ≤
        factor q * ‖U‖ * ‖V‖ := by
  let a := fun k => ‖endpoint q U k‖
  let b := fun k => ‖endpoint q V k‖
  obtain ⟨hs, hb⟩ := (strip_weighted_young q (NeZero.one_le : 1 ≤ q)).choose_spec.2 a b
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (endpoint_summable q U) (endpoint_summable q V)
  have hle : ∀ n, (stripBracket n ^ q * ‖convolution q U V n‖) ^ 2 ≤
      (stripBracket n ^ q * (∑' k, a k * b (n - k))) ^ 2 := by
    intro n
    have hnn := pow_nonneg (stripBracket_nonneg n) q
    apply pow_le_pow_left₀ (mul_nonneg hnn (norm_nonneg _))
    apply mul_le_mul_of_nonneg_left _ hnn
    simpa only [a, b, norm_mul, convolution] using
      norm_tsum_le_tsum_norm (summable_convolution q U V n).norm
  have hsum := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hle hs
  refine ⟨hsum, (Real.sqrt_le_sqrt (hsum.tsum_le_tsum hle hs)).trans ?_⟩
  simpa only [a, b, endpoint_norm, factor] using hb

private def product (q : ℕ) [NeZero q] (U V : StripEndpoint) : StripEndpoint :=
  packEnd q (convolution_bound q U V).1

private theorem endpoint_product (q : ℕ) [NeZero q] (U V : StripEndpoint) (n : ℤ) :
    endpoint q (product q U V) n = ∑' k, endpoint q U k * endpoint q V (n - k) := by
  rw [product, endpoint_packEnd]
  rfl

private theorem product_norm (q : ℕ) [NeZero q] (U V : StripEndpoint) :
    ‖product q U V‖ ≤ factor q * ‖U‖ * ‖V‖ := by
  rw [← endpoint_norm q, product, endpoint_packEnd]
  exact (convolution_bound q U V).2

private theorem product_comm (q : ℕ) [NeZero q] (U V : StripEndpoint) :
    product q U V = product q V U := by
  apply endpoint_ext q
  intro n
  rw [endpoint_product, endpoint_product,
    ← (Equiv.subLeft n).tsum_eq (fun k => endpoint q V k * endpoint q U (n-k))]
  apply tsum_congr
  intro k
  change _ = endpoint q V (n-k) * endpoint q U (n-(n-k))
  rw [sub_sub_cancel, mul_comm]

private theorem product_add_left (q : ℕ) [NeZero q] (U V W : StripEndpoint) :
    product q (U + V) W = product q U W + product q V W := by
  apply endpoint_ext q
  intro n
  simp only [endpoint_product, endpoint_add, add_mul]
  exact (summable_convolution q U W n).tsum_add (summable_convolution q V W n)

private theorem product_smul_left (q : ℕ) [NeZero q] (c : ℂ) (U V : StripEndpoint) :
    product q (c • U) V = c • product q U V := by
  apply endpoint_ext q
  intro n
  simp only [endpoint_product, endpoint_smul, mul_assoc, tsum_mul_left]

private theorem product_add_right (q : ℕ) [NeZero q] (U V W : StripEndpoint) :
    product q U (V + W) = product q U V + product q U W := by
  rw [product_comm _ U, product_add_left, product_comm _ V, product_comm _ W]

private theorem product_smul_right (q : ℕ) [NeZero q] (c : ℂ) (U V : StripEndpoint) :
    product q U (c • V) = c • product q U V := by
  rw [product_comm _ U, product_smul_left, product_comm _ V]

private theorem product_zero (q : ℕ) [NeZero q] (V : StripEndpoint) :
    product q 0 V = 0 := by
  have h := product_smul_left q 0 V V
  rwa [zero_smul, zero_smul] at h

set_option maxHeartbeats 600000 in
/-- Absolute summability of the three-factor series licenses both changes of
index in the associativity proof. -/
private theorem product_assoc_aux (u v w : ℤ → ℂ)
    (hu : Summable fun k => ‖u k‖) (hv : Summable fun k => ‖v k‖)
    (hw : Summable fun k => ‖w k‖) (n : ℤ) :
    (∑' k, (∑' j, u j * v (k-j)) * w (n-k)) =
      ∑' j, u j * (∑' k, v k * w (n-j-k)) := by
  have hi : Function.Injective (fun p : ℤ × ℤ => (p.1, p.2 - p.1)) := by
    rintro ⟨j,k⟩ ⟨l,m⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, he⟩ := h
    exact Prod.ext rfl (sub_left_injective he)
  have huv : Summable (fun p : ℤ × ℤ => ‖u p.1 * v (p.2 - p.1)‖) :=
    by
      have hz : Summable (fun p : ℤ × ℤ => ‖u p.1 * v p.2‖) :=
        Summable.mul_norm (f := u) (g := v) hu hv
      have hz' := hz.comp_injective hi
      exact hz'
  have hall : Summable (Function.uncurry (fun j k : ℤ => u j * v (k-j) * w (n-k))) := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
      (huv.mul_right (∑' l, ‖w l‖))
    intro p
    change ‖u p.1 * v (p.2 - p.1) * w (n - p.2)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hw.le_tsum (n-p.2) (fun i _ => norm_nonneg _))
      (norm_nonneg _)
  calc
    _ = ∑' k, ∑' j, u j * v (k-j) * w (n-k) := by simp_rw [tsum_mul_right]
    _ = ∑' j, ∑' k, u j * v (k-j) * w (n-k) := hall.tsum_comm
    _ = _ := by
      apply tsum_congr
      intro j
      rw [← (Equiv.addRight j).tsum_eq (fun k => u j * v (k-j) * w (n-k)), ← tsum_mul_left]
      apply tsum_congr
      intro k
      change u j * v (k+j-j) * w (n-(k+j)) = _
      rw [add_sub_cancel_right, show n-(k+j) = n-j-k by ring, mul_assoc]


private theorem product_assoc (q : ℕ) [NeZero q] (U V W : StripEndpoint) :
    product q (product q U V) W = product q U (product q V W) := by
  apply endpoint_ext q
  intro n
  simp only [endpoint_product]
  exact product_assoc_aux _ _ _ (summable_endpoint q U) (summable_endpoint q V)
    (summable_endpoint q W) n

private def unitMode : StripEndpoint := lp.single 2 0 1

private theorem endpoint_unitMode (q : ℕ) (n : ℤ) :
    endpoint q unitMode n = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst n
    simp [unitMode, endpoint, stripBracket, stripFreq]
  · simp [unitMode, endpoint, hn]

private theorem product_unit (q : ℕ) [NeZero q] (U : StripEndpoint) :
    product q unitMode U = U := by
  apply endpoint_ext q
  intro n
  rw [endpoint_product, tsum_eq_single 0]
  · simp [endpoint_unitMode]
  · intro k hk
    simp [endpoint_unitMode, hk]

variable [NeZero q]

private def scale (q : ℕ) [NeZero q] : ℂ := factor q

private theorem scale_ne (q : ℕ) [NeZero q] : scale q ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (factor_pos q).ne'

private theorem scale_norm (q : ℕ) [NeZero q] : ‖scale q‖ = factor q :=
  Complex.norm_real (factor q) |>.trans (Real.norm_of_nonneg (factor_pos q).le)

private def times (q : ℕ) [NeZero q] (U V : StripEndpoint) : StripEndpoint :=
  (scale q)⁻¹ • product q U V

private def identity (q : ℕ) [NeZero q] : StripEndpoint :=
  scale q • unitMode

private theorem times_comm (q : ℕ) [NeZero q] (U V : StripEndpoint) :
    times q U V = times q V U := by
  unfold times
  rw [product_comm]

private theorem times_one (q : ℕ) [NeZero q] (U : StripEndpoint) :
    times q (identity q) U = U := by
  unfold times identity
  rw [product_smul_left, product_unit, inv_smul_smul₀ (scale_ne q)]

private theorem times_zero (q : ℕ) [NeZero q] (U : StripEndpoint) :
    times q 0 U = 0 := by
  unfold times
  rw [product_zero, smul_zero]

private theorem times_assoc (q : ℕ) [NeZero q] (U V W : StripEndpoint) :
    times q (times q U V) W = times q U (times q V W) := by
  unfold times
  rw [product_smul_left, product_smul_right, product_assoc]

private theorem times_add (q : ℕ) [NeZero q] (U V W : StripEndpoint) :
    times q U (V+W) = times q U V + times q U W := by
  unfold times
  rw [product_add_right, smul_add]

private theorem times_add_left (q : ℕ) [NeZero q] (U V W : StripEndpoint) :
    times q (U+V) W = times q U W + times q V W := by
  unfold times
  rw [product_add_left, smul_add]

private theorem times_smul_left (q : ℕ) [NeZero q] (c : ℂ) (U V : StripEndpoint) :
    times q (c • U) V = c • times q U V := by
  unfold times
  rw [product_smul_left, smul_comm]

private theorem times_smul_right (q : ℕ) [NeZero q] (c : ℂ) (U V : StripEndpoint) :
    times q U (c • V) = c • times q U V := by
  unfold times
  rw [product_smul_right, smul_comm]

private theorem times_unpack (q : ℕ) [NeZero q] (U V : StripEndpoint) :
    (scale q)⁻¹ • times q U V =
    product q ((scale q)⁻¹ • U) ((scale q)⁻¹ • V) := by
  unfold times
  rw [product_smul_left, product_smul_right]

instance : CommRing (EndpointAlg q) where
  mul := times q
  one := identity q
  mul_assoc := times_assoc q
  one_mul := times_one q
  mul_one x := (times_comm q x _).trans (times_one q x)
  zero_mul := times_zero q
  mul_zero x := (times_comm q x _).trans (times_zero q x)
  left_distrib := times_add q
  right_distrib := times_add_left q
  mul_comm := times_comm q

instance : NormedCommRing (EndpointAlg q) where
  dist_eq U V := by rw [dist_comm, dist_eq_norm, sub_eq_add_neg, add_comm]
  norm_mul_le U V := by
    change ‖(scale q)⁻¹ • product q U V‖ ≤ ‖(U : StripEndpoint)‖ * ‖(V : StripEndpoint)‖
    rw [norm_smul, norm_inv, scale_norm, inv_mul_le_iff₀ (factor_pos q), ← mul_assoc]
    exact product_norm q U V

instance : Algebra ℂ (EndpointAlg q) :=
  Algebra.ofModule (times_smul_left q) (times_smul_right q)

instance : NormedAlgebra ℂ (EndpointAlg q) where
  norm_smul_le := norm_smul_le

/-- Return to the original, unscaled coordinates before using the Green bounds. -/
def unpack (U : EndpointAlg q) : StripEndpoint := (scale q)⁻¹ • (U : StripEndpoint)

def embed (q : ℕ) [NeZero q] (U : StripEndpoint) : EndpointAlg q :=
  scale q • U

theorem unpack_embed (q : ℕ) [NeZero q] (U : StripEndpoint) :
    unpack (embed q U) = U := inv_smul_smul₀ (scale_ne q) U

theorem embed_unpack (U : EndpointAlg q) : embed q (unpack U) = U :=
  smul_inv_smul₀ (scale_ne q) (U : StripEndpoint)

private theorem unpack_mul (U V : EndpointAlg q) :
    unpack (U * V) = product q (unpack U) (unpack V) :=
  times_unpack q U V

private theorem unpack_one :
    unpack (1 : EndpointAlg q) = unitMode :=
  inv_smul_smul₀ (scale_ne q) (unitMode)


theorem norm_eq (U : EndpointAlg q) : ‖U‖ = factor q * ‖unpack U‖ := by
  calc
    ‖U‖ = ‖scale q • unpack U‖ := congrArg norm (embed_unpack U).symm
    _ = _ := by rw [norm_smul, scale_norm]

def ofEndpoint (q : ℕ) [NeZero q] : StripEndpoint →L[ℂ] EndpointAlg q :=
  LinearMap.mkContinuous
    { toFun := embed q
      map_add' := fun x y => smul_add (scale q) x y
      map_smul' := fun c x => smul_comm (scale q) c x }
    (factor q) (fun x => by
      change ‖scale q • x‖ ≤ _
      rw [norm_smul, scale_norm])

def toEndpoint (q : ℕ) [NeZero q] : EndpointAlg q →L[ℂ] StripEndpoint :=
  LinearMap.mkContinuous
    { toFun := unpack
      map_add' := fun x y => smul_add (scale q)⁻¹ (x : StripEndpoint) (y : StripEndpoint)
      map_smul' := fun c x => smul_comm (scale q)⁻¹ c (x : StripEndpoint) }
    (factor q)⁻¹ (fun x => by
      change ‖(scale q)⁻¹ • (x : StripEndpoint)‖ ≤ _
      rw [norm_smul, norm_inv, scale_norm])

theorem toEndpoint_ofEndpoint (q : ℕ) [NeZero q] (V : StripEndpoint) :
    toEndpoint q (ofEndpoint q V) = V := unpack_embed q V

theorem ofEndpoint_toEndpoint (U : EndpointAlg q) :
    ofEndpoint q (toEndpoint q U) = U := embed_unpack U

theorem norm_ofEndpoint (q : ℕ) [NeZero q] (V : StripEndpoint) :
    ‖ofEndpoint q V‖ = factor q * ‖V‖ := by
  rw [norm_eq]
  change _ * ‖unpack (embed q V)‖ = _
  rw [unpack_embed]

def coeff (U : EndpointAlg q) : ℤ → ℂ := endpoint q (toEndpoint q U)

theorem coeff_ofEndpoint (q : ℕ) [NeZero q] (V : StripEndpoint) :
    coeff (ofEndpoint q V) = endpoint q V := by
  rw [coeff, toEndpoint_ofEndpoint]

@[ext] theorem ext {U V : EndpointAlg q} (h : ∀ n, coeff U n = coeff V n) : U = V := by
  have he : toEndpoint q U = toEndpoint q V := endpoint_ext q h
  exact (ofEndpoint_toEndpoint U).symm.trans
    ((congrArg (ofEndpoint q) he).trans (ofEndpoint_toEndpoint V))

theorem coeff_mul (U V : EndpointAlg q) (n : ℤ) :
    coeff (U * V) n = ∑' k, coeff U k * coeff V (n - k) := by
  change endpoint q (unpack (U * V)) n = _
  rw [unpack_mul, endpoint_product]
  rfl

theorem coeff_one (q : ℕ) [NeZero q] (n : ℤ) :
    coeff (1 : EndpointAlg q) n = if n = 0 then 1 else 0 := by
  change endpoint q (unpack 1) n = _
  rw [unpack_one, endpoint_unitMode]

theorem coeff_add (U V : EndpointAlg q) (n : ℤ) :
    coeff (U + V) n = coeff U n + coeff V n := by
  simp only [coeff, map_add, endpoint_add]

theorem coeff_smul (c : ℂ) (U : EndpointAlg q) (n : ℤ) :
    coeff (c • U) n = c * coeff U n := by
  simp only [coeff, map_smul, endpoint_smul]

/-- A single Fourier mode in the true angular amplitude normalization. -/
def mode (q : ℕ) [NeZero q] (m : ℤ) (z : ℂ) : EndpointAlg q :=
  ofEndpoint q (lp.single 2 m (stripBracket m ^ q • z))

theorem coeff_mode (q : ℕ) [NeZero q] (m : ℤ) (z : ℂ) (n : ℤ) :
    coeff (mode q m z) n = if n = m then z else 0 := by
  rw [mode, coeff_ofEndpoint, endpoint]
  by_cases h : n = m
  · subst n
    rw [lp.single_apply_self, inv_smul_smul₀ (pow_pos (stripBracket_pos' m) q).ne', if_pos rfl]
  · rw [lp.single_apply_ne _ _ _ h, smul_zero, if_neg h]

theorem norm_mode (q : ℕ) [NeZero q] (m : ℤ) (z : ℂ) :
    ‖mode q m z‖ = factor q * (stripBracket m ^ q * ‖z‖) := by
  rw [mode, norm_ofEndpoint, lp.norm_single (by norm_num), norm_smul,
    Real.norm_of_nonneg (pow_nonneg (stripBracket_nonneg m) q)]

theorem mode_mul_mode (q : ℕ) [NeZero q] (m n : ℤ) (z w : ℂ) :
    mode q m z * mode q n w = mode q (m + n) (z * w) := by
  apply ext
  intro k
  rw [coeff_mul, tsum_eq_single m, coeff_mode, coeff_mode, coeff_mode, if_pos rfl]
  · by_cases he : k = m + n
    · simp [he]
    · simp [he, show k - m ≠ n by omega]
  · intro j hj
    simp [coeff_mode, hj]

theorem mode_one (q : ℕ) [NeZero q] : mode q 0 1 = 1 := by
  apply ext
  intro n
  rw [coeff_mode, coeff_one]

theorem algebraMap_eq_mode (q : ℕ) [NeZero q] (z : ℂ) :
    algebraMap ℂ (EndpointAlg q) z = mode q 0 z := by
  apply ext
  intro n
  rw [Algebra.algebraMap_eq_smul_one, coeff_smul, coeff_one, coeff_mode]
  split <;> simp

theorem mode_pow (q : ℕ) [NeZero q] (m : ℤ) (z : ℂ) (n : ℕ) :
    mode q m z ^ n = mode q ((n : ℤ) * m) (z ^ n) := by
  induction n with
  | zero => simp [mode_one]
  | succ n ih =>
    rw [pow_succ, ih, mode_mul_mode, pow_succ, Nat.cast_succ, add_mul, one_mul]

theorem mode_unit (q : ℕ) [NeZero q] (m : ℤ) {z : ℂ} (hz : z ≠ 0) :
    mode q m z * mode q (-m) z⁻¹ = 1 := by
  rw [mode_mul_mode, add_neg_cancel, mul_inv_cancel₀ hz, mode_one]

theorem mode_isUnit (q : ℕ) [NeZero q] (m : ℤ) {z : ℂ} (hz : z ≠ 0) :
    IsUnit (mode q m z) :=
  ⟨⟨mode q m z, mode q (-m) z⁻¹, mode_unit q m hz,
    (mul_comm _ _).trans (mode_unit q m hz)⟩, rfl⟩

theorem mode_inverse (q : ℕ) [NeZero q] (m : ℤ) {z : ℂ} (hz : z ≠ 0) :
    Ring.inverse (mode q m z) = mode q (-m) z⁻¹ := by
  have he := congrArg (fun x => Ring.inverse (mode q m z) * x) (mode_unit q m hz)
  rw [← mul_assoc, Ring.inverse_mul_cancel _ (mode_isUnit q m hz), one_mul, mul_one] at he
  exact he.symm

theorem norm_mode_pow (q : ℕ) [NeZero q] (z : ℂ) (n : ℕ) :
    ‖mode q 1 z ^ n‖ = factor q * (stripBracket n ^ q * ‖z‖ ^ n) := by
  rw [mode_pow, norm_mode, mul_one, norm_pow]

theorem norm_mode_inverse_pow (q : ℕ) [NeZero q] {z : ℂ} (hz : z ≠ 0) (n : ℕ) :
    ‖Ring.inverse (mode q 1 z) ^ n‖ =
      factor q * (stripBracket n ^ q * ‖z‖⁻¹ ^ n) := by
  rw [mode_inverse q _ hz, mode_pow, norm_mode, norm_pow, norm_inv, mul_neg, mul_one]
  simp only [stripBracket, stripFreq_eq, Int.cast_neg, abs_neg]

/-! ### Pointwise evaluation -/

def phase (n : ℤ) (θ : ℝ) : ℂ := Complex.exp (↑((n : ℝ) * θ) * Complex.I)

theorem norm_phase (n : ℤ) (θ : ℝ) : ‖phase n θ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem phase_add (n m : ℤ) (θ : ℝ) :
    phase (n + m) θ = phase n θ * phase m θ := by
  rw [phase, phase, phase, Int.cast_add, add_mul, Complex.ofReal_add, add_mul,
    Complex.exp_add]

theorem phase_zero (θ : ℝ) : phase 0 θ = 1 := by simp [phase]

theorem summable_coeff (U : EndpointAlg q) : Summable fun n => ‖coeff U n‖ :=
  summable_endpoint q (toEndpoint q U)

theorem summable_eval (U : EndpointAlg q) (θ : ℝ) :
    Summable fun n => ‖coeff U n * phase n θ‖ := by
  simp only [norm_mul, norm_phase, mul_one]
  exact summable_coeff U

def value (U : EndpointAlg q) (θ : ℝ) : ℂ :=
  ∑' n, coeff U n * phase n θ

theorem value_mode (q : ℕ) [NeZero q] (m : ℤ) (z : ℂ) (θ : ℝ) :
    value (mode q m z) θ = z * phase m θ := by
  rw [value, tsum_eq_single m]
  · simp [coeff_mode]
  · intro n hn
    simp [coeff_mode, hn]

theorem value_one (q : ℕ) [NeZero q] (θ : ℝ) : value (1 : EndpointAlg q) θ = 1 := by
  rw [← mode_one q, value_mode, phase_zero, one_mul]

theorem value_add (U V : EndpointAlg q) (θ : ℝ) :
    value (U + V) θ = value U θ + value V θ := by
  simp only [value, coeff_add, add_mul]
  exact (summable_eval U θ).of_norm.tsum_add (summable_eval V θ).of_norm

theorem value_smul (c : ℂ) (U : EndpointAlg q) (θ : ℝ) :
    value (c • U) θ = c * value U θ := by
  simp only [value, coeff_smul, mul_assoc, tsum_mul_left]

private def reindex : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.2, p.1 - p.2)
  invFun p := (p.1 + p.2, p.1)
  left_inv := by rintro ⟨m,n⟩; simp
  right_inv := by rintro ⟨m,n⟩; simp

theorem value_mul (U V : EndpointAlg q) (θ : ℝ) :
    value (U * V) θ = value U θ * value V θ := by
  let u := fun n => coeff U n * phase n θ
  let v := fun n => coeff V n * phase n θ
  let p := fun x : ℤ × ℤ => u x.1 * v x.2
  have sp : Summable p := summable_mul_of_summable_norm (summable_eval U θ) (summable_eval V θ)
  have sr : Summable (fun x : ℤ × ℤ => p (reindex x)) := sp.comp_injective reindex.injective
  rw [value, value, value, tsum_mul_tsum_of_summable_norm (summable_eval U θ) (summable_eval V θ),
    ← reindex.tsum_eq p, sr.tsum_prod]
  apply tsum_congr
  intro n
  rw [coeff_mul, ← tsum_mul_right]
  apply tsum_congr
  intro k
  change coeff U k * coeff V (n-k) * phase n θ =
    coeff U k * phase k θ * (coeff V (n-k) * phase (n-k) θ)
  rw [mul_mul_mul_comm, ← phase_add, add_sub_cancel]

def eval (q : ℕ) [NeZero q] (θ : ℝ) : EndpointAlg q →ₐ[ℂ] ℂ where
  toFun U := value U θ
  map_one' := value_one q θ
  map_mul' U V := value_mul U V θ
  map_zero' := by
    have h := value_smul (0 : ℂ) (1 : EndpointAlg q) θ
    rwa [zero_smul, zero_mul] at h
  map_add' U V := value_add U V θ
  commutes' z := by
    rw [algebraMap_eq_mode, value_mode, phase_zero, mul_one]
    rfl

theorem eval_apply (q : ℕ) [NeZero q] (θ : ℝ) (U : EndpointAlg q) :
    eval q θ U = ∑' n, coeff U n * phase n θ := rfl

theorem eval_mode (q : ℕ) [NeZero q] (θ : ℝ) (m : ℤ) (z : ℂ) :
    eval q θ (mode q m z) = z * phase m θ := value_mode q m z θ

/-- The evaluation homomorphism is bounded, uniformly in the angle. -/
def evalCLM (q : ℕ) [NeZero q] (θ : ℝ) : EndpointAlg q →L[ℂ] ℂ :=
  (eval q θ).toContinuousLinearMap

theorem evalCLM_apply (q : ℕ) [NeZero q] (θ : ℝ) (U : EndpointAlg q) :
    evalCLM q θ U = eval q θ U := rfl

theorem norm_one (q : ℕ) [NeZero q] : ‖(1 : EndpointAlg q)‖ = factor q := by
  rw [← mode_one, norm_mode]
  simp [stripBracket, stripFreq]

theorem norm_eval_le (q : ℕ) [NeZero q] (θ : ℝ) (U : EndpointAlg q) :
    ‖eval q θ U‖ ≤ ‖U‖ * factor q := by
  rw [← norm_one]
  exact AlgHom.norm_apply_le_self_mul_norm_one _ _

theorem norm_evalCLM_le (q : ℕ) [NeZero q] (θ : ℝ) :
    ‖evalCLM q θ‖ ≤ factor q :=
  (evalCLM q θ).opNorm_le_bound (factor_pos q).le
    (fun U => (norm_eval_le q θ U).trans_eq (mul_comm _ _))

instance : NormedAlgebra ℝ (EndpointAlg q) :=
  NormedAlgebra.restrictScalars ℝ ℂ (EndpointAlg q)

/-- Real-analytic multiplication in the endpoint algebra. -/
theorem analyticAt_mul {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {p : P} {U V : P → EndpointAlg q} (hu : AnalyticAt ℝ U p) (hv : AnalyticAt ℝ V p) :
    AnalyticAt ℝ (fun y => U y * V y) p :=
  hu.mul hv

end EndpointAlg
end FPW

end
