import FPW.Prelude
import FPW.ExteriorConnected
import FPW.WallRecovery
import FPW.ModeBanach
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.Deriv.Slope

noncomputable section

namespace FPW
open Metric Set Filter
open scoped NNReal Topology

/-- Geometric conclusions for a pair of central domains before attaching the
common array. Both size bounds include the closure, as required for separation. -/
structure ShapeGeometry (A : ℝ) (H O : Set ℂ) : Prop where
  inner_jordan : Jordan H
  outer_jordan : Jordan O
  inner_connected : IsConnected (exterior H)
  outer_connected : IsConnected (exterior O)
  inner_bound : closure H ⊆ closedBall (0 : ℂ) (2*A)
  outer_bound : closure O ⊆ closedBall (0 : ℂ) (2*A)
  nested : closure H ⊆ O
  strict : H ⊂ O
  gap : ∃ z ∈ O, z ∉ closure H

variable {f : ℂ → ℂ} {K : ℝ≥0}

private theorem shape_approximates_id (hf : LipschitzWith K f) :
    ApproximatesLinearOn (fun z => z + f z)
      (ContinuousLinearEquiv.refl ℝ ℂ : ℂ →L[ℝ] ℂ) univ K := by
  intro x _ y _
  change ‖x + f x - (y + f y) - (x - y)‖ ≤ (K : ℝ) * ‖x - y‖
  rw [show x + f x - (y + f y) - (x - y) = f x - f y by ring]
  exact hf.norm_sub_le x y

/-- The globally small Lipschitz displacement gives a homeomorphism of the
whole plane. No differentiability of the displacement is assumed. -/
def shapeHomeomorph (hf : LipschitzWith K f) (hK : K < 1) : ℂ ≃ₜ ℂ :=
  ApproximatesLinearOn.toHomeomorph _ (f' := ContinuousLinearEquiv.refl ℝ ℂ)
    (shape_approximates_id hf) (Or.inr (by
      change K < ‖ContinuousLinearMap.id ℝ ℂ‖₊⁻¹
      rwa [ContinuousLinearMap.nnnorm_id, inv_one]))

@[simp] theorem shapeHomeomorph_apply (hf : LipschitzWith K f) (hK : K < 1) (z : ℂ) :
    shapeHomeomorph hf hK z = z + f z := rfl

theorem shapeHomeomorph_lipschitz (hf : LipschitzWith K f) (hK : K < 1) :
    LipschitzWith (1 + K) (shapeHomeomorph hf hK) :=
  LipschitzWith.id.add hf

theorem shapeHomeomorph_antilipschitz (hf : LipschitzWith K f) (hK : K < 1) :
    AntilipschitzWith (1 - K)⁻¹ (shapeHomeomorph hf hK) := by
  have h := AntilipschitzWith.id.add_lipschitzWith hf (by rwa [inv_one])
  rw [inv_one] at h
  exact h

theorem shapeHomeomorph_norm_lower (hf : LipschitzWith K f) (hK : K < 1) (x y : ℂ) :
    (1 - (K : ℝ)) * ‖x - y‖ ≤ ‖shapeHomeomorph hf hK x - shapeHomeomorph hf hK y‖ := by
  have h := hf.norm_sub_le y x
  rw [norm_sub_rev y x] at h
  rw [shapeHomeomorph_apply, shapeHomeomorph_apply,
    show x + f x - (y + f y) = (x - y) - (f y - f x) by ring]
  exact le_trans (by linarith) (norm_sub_norm_le (x - y) (f y - f x))

def shapeDomain (e : ℂ ≃ₜ ℂ) (r : ℝ) : Set ℂ := e '' ball (0 : ℂ) r

def shapeWall (e : ℂ ≃ₜ ℂ) (r : ℝ) : ℝ → ℂ := e ∘ circleMap 0 r

theorem shapeWall_apply (e : ℂ ≃ₜ ℂ) (r t : ℝ) :
    shapeWall e r t = e ((r : ℂ) * wallPhase t) := by
  simp only [shapeWall, Function.comp_apply, circleMap_zero, wallPhase]

theorem shapeDomain_closure (e : ℂ ≃ₜ ℂ) {r : ℝ} (hr : 0 < r) :
    closure (shapeDomain e r) = e '' closedBall (0 : ℂ) r := by
  rw [shapeDomain, ← e.image_closure, closure_ball 0 hr.ne']

theorem shapeWall_range (e : ℂ ≃ₜ ℂ) {r : ℝ} (hr : 0 < r) :
    range (shapeWall e r) = frontier (shapeDomain e r) := by
  rw [shapeWall, range_comp, range_circleMap, abs_of_pos hr,
    shapeDomain, ← e.image_frontier, frontier_ball 0 hr.ne']

theorem shapeWall_eq_iff (e : ℂ ≃ₜ ℂ) {r : ℝ} (hr : 0 < r) (t u : ℝ) :
    shapeWall e r t = shapeWall e r u ↔ ∃ n : ℤ, t - u = n * (2 * Real.pi) := by
  rw [shapeWall, Function.comp_apply, Function.comp_apply, e.injective.eq_iff,
    circleMap_eq_circleMap_iff 0 hr.ne']
  refine exists_congr fun n => ?_
  rw [← mul_assoc, ← add_mul, mul_left_inj' Complex.I_ne_zero, sub_eq_iff_eq_add']
  norm_cast

/-- Pass the lower distance estimate to the tangential derivative through
real difference quotients. Only the parametrized image needs a derivative. -/
theorem shapeWall_deriv_lower (hf : LipschitzWith K f) (hK : K < 1)
    {r : ℝ} (hr : 0 < r) {t : ℝ}
    (hd : DifferentiableAt ℝ (shapeWall (shapeHomeomorph hf hK) r) t) :
    (1 - (K : ℝ)) * r ≤ ‖deriv (shapeWall (shapeHomeomorph hf hK) r) t‖ := by
  have h : (1 - (K : ℝ)) * ‖deriv (circleMap 0 r) t‖ ≤
      ‖deriv (shapeWall (shapeHomeomorph hf hK) r) t‖ := by
    refine le_of_tendsto_of_tendsto'
      (((differentiable_circleMap 0 r t).hasDerivAt.tendsto_slope.norm).const_mul _)
      hd.hasDerivAt.tendsto_slope.norm ?_
    intro u
    rw [slope_def_module, slope_def_module, norm_smul, norm_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (shapeHomeomorph_norm_lower hf hK (circleMap 0 r u) (circleMap 0 r t)) (norm_nonneg _)
  simpa only [deriv_circleMap, norm_mul, norm_circleMap_zero, Complex.norm_I, mul_one,
    abs_of_pos hr] using h

theorem shapeWall_deriv_ne_zero (hf : LipschitzWith K f) (hK : K < 1)
    {r : ℝ} (hr : 0 < r) {t : ℝ}
    (hd : DifferentiableAt ℝ (shapeWall (shapeHomeomorph hf hK) r) t) :
    deriv (shapeWall (shapeHomeomorph hf hK) r) t ≠ 0 :=
  norm_pos_iff.mp ((mul_pos (sub_pos.mpr (NNReal.coe_lt_one.mpr hK)) hr).trans_le
    (shapeWall_deriv_lower hf hK hr hd))

theorem jordan_shapeDomain (hf : LipschitzWith K f) (hK : K < 1) {r : ℝ} (hr : 0 < r)
    (ha : AnalyticOnNhd ℝ (shapeWall (shapeHomeomorph hf hK) r) univ) :
    Jordan (shapeDomain (shapeHomeomorph hf hK) r) := by
  let e := shapeHomeomorph hf hK
  refine ⟨e.isOpenMap _ isOpen_ball, (jordan_ball 0 hr).2.1.image e e.continuous.continuousOn,
    ((isCompact_closedBall (0 : ℂ) r).image e.continuous).isBounded.subset
      (image_mono ball_subset_closedBall), shapeWall e r, shapeWall_range e hr,
    ?_, shapeWall_eq_iff e hr⟩
  intro t
  have ht := ha t (mem_univ _)
  exact ⟨ht, shapeWall_deriv_ne_zero hf hK hr ht.differentiableAt⟩

/-- One point of the open annulus survives any injective deformation. -/
theorem shapeDomain_gap (e : ℂ ≃ₜ ℂ) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ z ∈ shapeDomain e b, z ∉ closure (shapeDomain e a) := by
  obtain ⟨m, ham, hmb⟩ := exists_between hab
  have hm : ‖circleMap 0 m 0‖ = m := by
    rw [norm_circleMap_zero, abs_of_pos (ha.trans ham)]
  refine ⟨e (circleMap 0 m 0), ?_, ?_⟩
  · rw [shapeDomain, e.injective.mem_set_image, mem_ball, dist_zero_right, hm]
    exact hmb
  · rw [shapeDomain_closure e ha, e.injective.mem_set_image, mem_closedBall, dist_zero_right, hm]
    exact ham.not_ge

theorem shapeDomain_nested (e : ℂ ≃ₜ ℂ) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    closure (shapeDomain e a) ⊆ shapeDomain e b := by
  rw [shapeDomain_closure e ha, shapeDomain]
  exact image_mono (closedBall_subset_ball hab)

theorem shapeDomain_strict (e : ℂ ≃ₜ ℂ) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    shapeDomain e a ⊂ shapeDomain e b := by
  obtain ⟨z, hzo, hzh⟩ := shapeDomain_gap e ha hab
  exact ssubset_iff_exists.mpr
    ⟨subset_closure.trans (shapeDomain_nested e ha hab), z, hzo, fun hz => hzh (subset_closure hz)⟩

/-- The bound on the displacement is needed only on the original closed disk. -/
theorem shapeDomain_closure_in_ball (hf : LipschitzWith K f) (hK : K < 1)
    {b A : ℝ} (hb : 0 < b)
    (hbound : ∀ z ∈ closedBall (0 : ℂ) b, ‖f z‖ < 2*A - b) :
    closure (shapeDomain (shapeHomeomorph hf hK) b) ⊆ ball (0 : ℂ) (2*A) := by
  rw [shapeDomain_closure _ hb]
  rintro _ ⟨z, hz, rfl⟩
  have hfz := hbound z hz
  rw [mem_closedBall, dist_zero_right] at hz
  rw [mem_ball, dist_zero_right, shapeHomeomorph_apply]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- A displacement cut off near the origin automatically satisfies the size
bound when the base disk has radius at most A. -/
theorem shape_displacement_bound_of_zero (hf : LipschitzWith K f) (hK : K < 1)
    (hzero : f 0 = 0) {b A : ℝ} (hb : 0 < b) (hbA : b ≤ A) :
    ∀ z ∈ closedBall (0 : ℂ) b, ‖f z‖ < 2*A - b := by
  intro z hz
  rw [mem_closedBall, dist_zero_right] at hz
  have h := hf.norm_sub_le z 0
  rw [hzero, sub_zero, sub_zero] at h
  have hk := mul_lt_mul_of_pos_right (NNReal.coe_lt_one.mpr hK) hb
  exact (h.trans (mul_le_mul_of_nonneg_left hz K.coe_nonneg)).trans_lt (by linarith)

/-- Geometry for both analytic walls of one small global deformation. -/
theorem shapeGeometry_of_lipschitz (hf : LipschitzWith K f) (hK : K < 1)
    {a b A : ℝ} (ha : 0 < a) (hab : a < b)
    (hbound : ∀ z ∈ closedBall (0 : ℂ) b, ‖f z‖ < 2*A - b)
    (hinner : AnalyticOnNhd ℝ (shapeWall (shapeHomeomorph hf hK) a) univ)
    (houter : AnalyticOnNhd ℝ (shapeWall (shapeHomeomorph hf hK) b) univ) :
    ShapeGeometry A (shapeDomain (shapeHomeomorph hf hK) a)
      (shapeDomain (shapeHomeomorph hf hK) b) := by
  let e := shapeHomeomorph hf hK
  have hb := ha.trans hab
  have hn := shapeDomain_nested e ha hab
  have ho := (shapeDomain_closure_in_ball hf hK hb hbound).trans ball_subset_closedBall
  exact ⟨jordan_shapeDomain hf hK ha hinner, jordan_shapeDomain hf hK hb houter,
    isConnected_exterior_image_ball e 0 ha, isConnected_exterior_image_ball e 0 hb,
    hn.trans (subset_closure.trans ho), ho, hn,
    shapeDomain_strict e ha hab, shapeDomain_gap e ha hab⟩

section Recovered

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Identify the boundary parametrization with the trace supplied by the
rotation argument. The displacement is prescribed only on this circle. -/
theorem shapeWall_eq_recoveredWall (hf : LipschitzWith K f) (hK : K < 1)
    (r : ℝ) (ev : ℝ → X →L[ℝ] ℂ) (g : X)
    (htrace : ∀ t, f ((r : ℂ) * wallPhase t) = (r : ℂ) * wallPhase t * ev t g) :
    shapeWall (shapeHomeomorph hf hK) r = recoveredWall r ev g := by
  funext t
  rw [shapeWall_apply, shapeHomeomorph_apply, htrace, recoveredWall, mul_add, mul_one]

/-- The same displacement must realize both traces of the same shape g. -/
theorem shapeGeometry_of_recoveredWalls (hf : LipschitzWith K f) (hK : K < 1)
    {a b A : ℝ} (ha : 0 < a) (hab : a < b)
    (hbound : ∀ z ∈ closedBall (0 : ℂ) b, ‖f z‖ < 2*A - b)
    (ev₀ ev₁ : ℝ → X →L[ℝ] ℂ) (g : X)
    (h₀ : ∀ t, f ((a : ℂ) * wallPhase t) = (a : ℂ) * wallPhase t * ev₀ t g)
    (h₁ : ∀ t, f ((b : ℂ) * wallPhase t) = (b : ℂ) * wallPhase t * ev₁ t g)
    (ha₀ : AnalyticOnNhd ℝ (recoveredWall a ev₀ g) univ)
    (ha₁ : AnalyticOnNhd ℝ (recoveredWall b ev₁ g) univ) :
    ShapeGeometry A (shapeDomain (shapeHomeomorph hf hK) a)
      (shapeDomain (shapeHomeomorph hf hK) b) := by
  apply shapeGeometry_of_lipschitz hf hK ha hab hbound
  · rwa [shapeWall_eq_recoveredWall hf hK a ev₀ g h₀]
  · rwa [shapeWall_eq_recoveredWall hf hK b ev₁ g h₁]

end Recovered

section TraceExtension

/-- Extend compatible values on an arbitrary family of marked points,
allowing repeats. Extending the two real coordinates costs at most a factor
of two in the Lipschitz bound. -/
theorem extend_complex_values {ι : Type*} (p q : ι → ℂ) {L : ℝ≥0}
    (h : ∀ i j, ‖q i - q j‖ ≤ (L : ℝ) * ‖p i - p j‖) :
    ∃ F : ℂ → ℂ, LipschitzWith (L + L) F ∧ ∀ i, F (p i) = q i := by
  classical
  let u : ℂ → ℂ := fun z => if hz : ∃ i, p i = z then q (Classical.choose hz) else 0
  have he (i : ι) : u (p i) = q i := by
    have hi : ∃ j, p j = p i := ⟨i, rfl⟩
    simp only [u, dif_pos hi]
    have hle := h (Classical.choose hi) i
    rw [Classical.choose_spec hi, sub_self, norm_zero, mul_zero] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp (hle.antisymm (norm_nonneg _)))
  have hre : LipschitzOnWith L (fun z => (u z).re) (range p) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [Real.dist_eq, dist_eq_norm, he, he, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (h i j)
  have him : LipschitzOnWith L (fun z => (u z).im) (range p) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [Real.dist_eq, dist_eq_norm, he, he, ← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans (h i j)
  obtain ⟨v, hv, hev⟩ := hre.extend_real
  obtain ⟨w, hw, hew⟩ := him.extend_real
  refine ⟨fun z => ⟨v z, w z⟩, LipschitzWith.of_dist_le_mul ?_, ?_⟩
  · intro x y
    rw [dist_eq_norm, NNReal.coe_add, add_mul]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_)
    · change |v x - v y| ≤ _
      rw [← Real.dist_eq]
      exact hv.dist_le_mul x y
    · change |w x - w y| ≤ _
      rw [← Real.dist_eq]
      exact hw.dist_le_mul x y
  · intro i
    apply Complex.ext
    · exact (hev (mem_range_self i)).symm.trans (congrArg Complex.re (he i))
    · exact (hew (mem_range_self i)).symm.trans (congrArg Complex.im (he i))

/-- A bound in the chordal metric on the unit circle, suitable for direct
estimates of absolutely convergent Fourier series. -/
structure SmallWallTrace (η : ℝ) (v : ℝ → ℂ) : Prop where
  bound : ∀ t, ‖v t‖ ≤ η
  chord : ∀ t u, ‖v t - v u‖ ≤ η * ‖wallPhase t - wallPhase u‖

private theorem marked_norm (r : ℝ) (hr : 0 < r) (t : ℝ) :
    ‖(r : ℂ) * wallPhase t‖ = r := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
    show ‖wallPhase t‖ = 1 from Complex.norm_exp_ofReal_mul_I t, mul_one]

private theorem marked_trace_same {η r : ℝ} {v : ℝ → ℂ} (hr : 0 < r) (hη : η ≤ 1/8)
    (hv : SmallWallTrace η v) (t u : ℝ) :
    ‖(r : ℂ) * wallPhase t * v t - (r : ℂ) * wallPhase u * v u‖ ≤
      (1/4 : ℝ) * ‖(r : ℂ) * wallPhase t - (r : ℂ) * wallPhase u‖ := by
  have hchord : ‖(r : ℂ) * wallPhase t - (r : ℂ) * wallPhase u‖ =
      r * ‖wallPhase t - wallPhase u‖ := by
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  rw [show (r : ℂ) * wallPhase t * v t - (r : ℂ) * wallPhase u * v u =
    (r : ℂ) * wallPhase t * (v t - v u) +
      ((r : ℂ) * wallPhase t - (r : ℂ) * wallPhase u) * v u by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, marked_norm r hr t, norm_mul, hchord]
  calc
    _ ≤ r * (η * ‖wallPhase t - wallPhase u‖) +
          r * ‖wallPhase t - wallPhase u‖ * η :=
      add_le_add (mul_le_mul_of_nonneg_left (hv.chord t u) hr.le)
        (mul_le_mul_of_nonneg_left (hv.bound u) (mul_nonneg hr.le (norm_nonneg _)))
    _ = 2 * η * (r * ‖wallPhase t - wallPhase u‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hr.le (norm_nonneg _))

private theorem marked_trace_across {η a b : ℝ} {v w : ℝ → ℂ} (ha : 0 < a) (hb : 0 < b)
    (hgap : (a+b) * η ≤ (b-a)/4) (hv : SmallWallTrace η v)
    (hw : SmallWallTrace η w) (t u : ℝ) :
    ‖(a : ℂ) * wallPhase t * v t - (b : ℂ) * wallPhase u * w u‖ ≤
      (1/4 : ℝ) * ‖(a : ℂ) * wallPhase t - (b : ℂ) * wallPhase u‖ := by
  have hdist := norm_sub_norm_le ((b : ℂ) * wallPhase u) ((a : ℂ) * wallPhase t)
  rw [marked_norm b hb, marked_norm a ha, norm_sub_rev] at hdist
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, marked_norm a ha, norm_mul, marked_norm b hb]
  have h₀ := mul_le_mul_of_nonneg_left (hv.bound t) ha.le
  have h₁ := mul_le_mul_of_nonneg_left (hw.bound u) hb.le
  linarith

private theorem marked_trace_fixed {η r A : ℝ} {v : ℝ → ℂ} (hr : 0 < r) (hrA : r ≤ A)
    (hη : η ≤ 1/8) (hv : SmallWallTrace η v) {z : ℂ} (hz : z = 0 ∨ 2*A ≤ ‖z‖)
    (t : ℝ) :
    ‖0 - (r : ℂ) * wallPhase t * v t‖ ≤
      (1/4 : ℝ) * ‖z - (r : ℂ) * wallPhase t‖ := by
  have hdist : r ≤ ‖z - (r : ℂ) * wallPhase t‖ := by
    rcases hz with rfl | h
    · rw [zero_sub, norm_neg, marked_norm r hr]
    · have hl := norm_sub_norm_le z ((r : ℂ) * wallPhase t)
      rw [marked_norm r hr] at hl
      linarith
  rw [zero_sub, norm_neg, norm_mul, marked_norm r hr]
  have h := mul_le_mul_of_nonneg_left ((hv.bound t).trans hη) hr.le
  linarith

/-- Prescribe the two traces, the origin and every point outside the support
disk simultaneously. Repeated angle labels require no choice of branch. -/
theorem extend_small_wall_displacements {a b A η : ℝ} {v w : ℝ → ℂ}
    (ha : 0 < a) (hab : a < b) (hbA : b ≤ A)
    (hη : η ≤ 1/8) (hgap : (a+b) * η ≤ (b-a)/4)
    (hv : SmallWallTrace η v) (hw : SmallWallTrace η w) :
    ∃ F : ℂ → ℂ, LipschitzWith (1/2) F ∧ F 0 = 0 ∧
      (∀ z : ℂ, 2*A ≤ ‖z‖ → F z = 0) ∧
      (∀ t, F ((a : ℂ) * wallPhase t) = (a : ℂ) * wallPhase t * v t) ∧
      (∀ t, F ((b : ℂ) * wallPhase t) = (b : ℂ) * wallPhase t * w t) := by
  let I := {z : ℂ // z = 0 ∨ 2*A ≤ ‖z‖} ⊕ (ℝ ⊕ ℝ)
  let p : I → ℂ := Sum.elim Subtype.val (Sum.elim
    (fun t => (a : ℂ) * wallPhase t) (fun t => (b : ℂ) * wallPhase t))
  let q : I → ℂ := Sum.elim (fun _ => 0) (Sum.elim
    (fun t => (a : ℂ) * wallPhase t * v t) (fun t => (b : ℂ) * wallPhase t * w t))
  let L : ℝ≥0 := ⟨1/4, by norm_num⟩
  have hb := ha.trans hab
  have haA := hab.le.trans hbA
  have hl : ∀ i j, ‖q i - q j‖ ≤ (L : ℝ) * ‖p i - p j‖ := by
    rintro (x | t | s) (y | u | z)
    · change ‖(0 : ℂ) - 0‖ ≤ _
      rw [sub_self, norm_zero]
      exact mul_nonneg L.coe_nonneg (norm_nonneg _)
    · exact marked_trace_fixed ha haA hη hv x.property u
    · exact marked_trace_fixed hb hbA hη hw x.property z
    · rw [norm_sub_rev, norm_sub_rev (p _) (p _)]
      exact marked_trace_fixed ha haA hη hv y.property t
    · exact marked_trace_same ha hη hv t u
    · exact marked_trace_across ha hb hgap hv hw t z
    · rw [norm_sub_rev, norm_sub_rev (p _) (p _)]
      exact marked_trace_fixed hb hbA hη hw y.property s
    · rw [norm_sub_rev, norm_sub_rev (p _) (p _)]
      exact marked_trace_across ha hb hgap hv hw u s
    · exact marked_trace_same hb hη hw s z
  obtain ⟨F, hF, hmark⟩ := extend_complex_values p q hl
  have heq : L + L = 1/2 := by
    apply NNReal.eq
    rw [NNReal.coe_add]
    change (1/4 : ℝ) + 1/4 = ((1/2 : ℝ≥0) : ℝ)
    norm_num
  rw [heq] at hF
  exact ⟨F, hF, hmark (.inl ⟨0, Or.inl rfl⟩),
    fun z hz => hmark (.inl ⟨z, Or.inr hz⟩),
    fun t => hmark (.inr (.inl t)), fun t => hmark (.inr (.inr t))⟩

/-- Geometric realization from two analytic traces with small chordal
Lipschitz bounds. The maps outside the two circles are constructed here. -/
theorem shapeGeometry_of_small_traces
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a b A η : ℝ} (ha : 0 < a) (hab : a < b) (hbA : b ≤ A)
    (hη : η ≤ 1/8) (hgap : (a+b) * η ≤ (b-a)/4)
    (ev₀ ev₁ : ℝ → X →L[ℝ] ℂ) (g : X)
    (hv : SmallWallTrace η (fun t => ev₀ t g))
    (hw : SmallWallTrace η (fun t => ev₁ t g))
    (ha₀ : AnalyticOnNhd ℝ (recoveredWall a ev₀ g) univ)
    (ha₁ : AnalyticOnNhd ℝ (recoveredWall b ev₁ g) univ) :
    ∃ e : ℂ ≃ₜ ℂ, e 0 = 0 ∧ (∀ z : ℂ, 2*A ≤ ‖z‖ → e z = z) ∧
      shapeWall e a = recoveredWall a ev₀ g ∧ shapeWall e b = recoveredWall b ev₁ g ∧
      ShapeGeometry A (shapeDomain e a) (shapeDomain e b) := by
  obtain ⟨F, hF, h0, hfix, h₀, h₁⟩ :=
    extend_small_wall_displacements ha hab hbA hη hgap hv hw
  have hhalf : (1/2 : ℝ≥0) < 1 := by norm_num
  have hbound := shape_displacement_bound_of_zero hF hhalf h0 (ha.trans hab) hbA
  refine ⟨shapeHomeomorph hF hhalf, ?_, ?_,
    shapeWall_eq_recoveredWall hF hhalf a ev₀ g h₀,
    shapeWall_eq_recoveredWall hF hhalf b ev₁ g h₁,
    shapeGeometry_of_recoveredWalls hF hhalf ha hab hbound ev₀ ev₁ g h₀ h₁ ha₀ ha₁⟩
  · rw [shapeHomeomorph_apply, h0, add_zero]
  · intro z hz
    rw [shapeHomeomorph_apply, hfix z hz, add_zero]

/-- The explicit trace thresholds hold on a neighborhood of zero for every
fixed pair of radii and every finite linear evaluation bound. -/
theorem eventually_small_wall_bounds {X : Type*} [NormedAddCommGroup X]
    {a b : ℝ} (hab : a < b) (C : ℝ) :
    ∀ᶠ g : X in 𝓝 0, C * ‖g‖ ≤ 1/8 ∧ (a+b) * (C * ‖g‖) ≤ (b-a)/4 := by
  have hc : Continuous (fun g : X => C * ‖g‖) := by fun_prop
  have ht : Tendsto (fun g : X => C * ‖g‖) (𝓝 0) (𝓝 0) := by
    simpa only [norm_zero, mul_zero] using hc.tendsto (0 : X)
  have hu : Tendsto (fun g : X => (a+b) * (C * ‖g‖)) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul (a+b)
  filter_upwards [ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1/8 by norm_num)),
    hu.eventually (gt_mem_nhds (show 0 < (b-a)/4 by linarith))] with g hg hg'
  exact ⟨le_of_lt hg, le_of_lt hg'⟩

end TraceExtension

namespace ModeBanach

theorem smallWallTrace_ev {L x : ℝ} {s : ℕ} (hx : x ∈ Icc 0 (2*L)) (hs : 3 ≤ s)
    (g : Space) : SmallWallTrace (traceBound s * ‖g‖) (fun t => ev L x s t g) :=
  ⟨fun t => ev_bound hx hs t g, fun t u => ev_lipschitz hx hs t u g⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {F : Space × V → Space} {G : V → Space} {v₀ : V} {r δ : ℝ}
  {a b A L : ℝ} {s : ℕ}

/-- Both traces are evaluated on the same weighted Fourier element. Rotation
covariance supplies their analyticity. This construction realizes the two
boundaries and does not prescribe an interior conformal parametrization. -/
theorem shapeGeometry_of_implicit (hG : IsImplicitWall F v₀ G r δ K)
    {v : ℝ → V} (hv₀ : v 0 ∈ ball v₀ δ) (hv : AnalyticAt ℝ v 0)
    (hcov : ∀ᶠ α in 𝓝 (0 : ℝ), ∀ y, ‖y‖ < r → F (y, v 0) = 0 → F (rotate α y, v α) = 0)
    (ha : 0 < a) (hab : a < b) (hbA : b ≤ A) (hL : 0 < L) (hs : 3 ≤ s)
    (hη : traceBound s * ‖G (v 0)‖ ≤ 1/8)
    (hgap : (a+b) * (traceBound s * ‖G (v 0)‖) ≤ (b-a)/4) :
    ∃ e : ℂ ≃ₜ ℂ, e 0 = 0 ∧ (∀ z : ℂ, 2*A ≤ ‖z‖ → e z = z) ∧
      shapeWall e a = recoveredWall a (ev L 0 s) (G (v 0)) ∧
      shapeWall e b = recoveredWall b (ev L L s) (G (v 0)) ∧
      ShapeGeometry A (shapeDomain e a) (shapeDomain e b) := by
  have h₀ : (0 : ℝ) ∈ Icc 0 (2*L) := ⟨le_rfl, by linarith⟩
  have h₁ : L ∈ Icc 0 (2*L) := ⟨hL.le, by linarith⟩
  exact shapeGeometry_of_small_traces ha hab hbA hη hgap (ev L 0 s) (ev L L s) (G (v 0))
    (smallWallTrace_ev h₀ hs _) (smallWallTrace_ev h₁ hs _)
    (analytic_wall hG hv₀ hv hcov h₀ hs a) (analytic_wall hG hv₀ hv hcov h₁ hs b)

/-- The size conditions can be absorbed in one neighborhood of the base
input. On that neighborhood only the fixed input's analytic rotation orbit
and covariance are needed to obtain the two exact physical frontiers. -/
theorem eventually_shapeGeometry_of_implicit (hG : IsImplicitWall F v₀ G r δ K)
    (ha : 0 < a) (hab : a < b) (hbA : b ≤ A) (hL : 0 < L) (hs : 3 ≤ s) :
    ∀ᶠ w in 𝓝 v₀, ∀ v : ℝ → V, v 0 = w → AnalyticAt ℝ v 0 →
      (∀ᶠ α in 𝓝 (0 : ℝ), ∀ y, ‖y‖ < r → F (y, v 0) = 0 → F (rotate α y, v α) = 0) →
      ∃ H O : Set ℂ, ShapeGeometry A H O ∧
        frontier H = range (recoveredWall a (ev L 0 s) (G w)) ∧
        frontier O = range (recoveredWall b (ev L L s) (G w)) := by
  have ht : Tendsto G (𝓝 v₀) (𝓝 0) := by
    simpa only [hG.at_base] using
      (hG.analytic v₀ (mem_ball_self hG.input_pos)).continuousAt.tendsto
  filter_upwards [ht.eventually (eventually_small_wall_bounds hab (traceBound s)),
    ball_mem_nhds v₀ hG.input_pos] with w hw hwδ
  intro v heq hv hcov
  subst w
  obtain ⟨e, _, _, hei, heo, hg⟩ :=
    shapeGeometry_of_implicit hG hwδ hv hcov ha hab hbA hL hs hw.1 hw.2
  exact ⟨shapeDomain e a, shapeDomain e b, hg,
    by rw [← hei, shapeWall_range e ha],
    by rw [← heo, shapeWall_range e (ha.trans hab)]⟩

end ModeBanach

end FPW
