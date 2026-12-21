import FPW.RegularWaveLadder

/-!
# Regular wave series solve the Helmholtz equation on the open ball

A summable bound for the angular order and its two neighbours suffices
to differentiate once. Applying the same result to the shifted series
gives all finite orders of regularity. The two opposite second shifts
cancel in the Laplacian.
-/

noncomputable section

namespace FPW.RegularInput

open Set Metric Filter Topology

def waveSeries (u : ℤ → ℂ) (k : ℤ) (x : ℂ) : ℂ := ∑' n : ℤ, u n * wave (n + k) x

def waveSeriesD (u : ℤ → ℂ) (k n : ℤ) (x : ℂ) : ℂ →L[ℝ] ℂ :=
  u n • fderiv ℝ (wave (n + k)) x

def waveSeriesBound (u : ℤ → ℂ) (k : ℤ) (b : ℝ) (n : ℤ) : ℝ :=
  ‖u n‖ * besselLeading (n + (k - 1)).natAbs b + ‖u n‖ * besselLeading (n + (k + 1)).natAbs b

variable {R : ℝ} {u : ℤ → ℂ} {k : ℤ} {x : ℂ}

theorem waveSeriesD_bound {b : ℝ} (hx : ‖x‖ ≤ b) (u : ℤ → ℂ) (k n : ℤ) :
    ‖waveSeriesD u k n x‖ ≤ waveSeriesBound u k b n := by
  rw [waveSeriesD, norm_smul, waveSeriesBound, ← mul_add, ← add_sub_assoc, ← add_assoc]
  exact mul_le_mul_of_nonneg_left (wave_fderiv_norm_bound (n + k) hx) (norm_nonneg _)

theorem Converges.summable (h : Converges R u k) (hx : ‖x‖ < R) :
    Summable (fun n : ℤ => u n * wave (n + k) x) := by
  obtain ⟨b,hxb,hb⟩ := exists_between hx
  refine Summable.of_norm_bounded (h b ⟨(norm_nonneg _).trans_lt hxb, hb⟩) fun n => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (wave_norm_bound _ hxb.le) (norm_nonneg _)

theorem Converges.derivBound (h : Converges R u k) {b : ℝ} (hb : b ∈ Ioo 0 R) :
    Summable (waveSeriesBound u k b) := (h.prev b hb).add (h.next b hb)

theorem Converges.summableD (h : Converges R u k) (hx : ‖x‖ < R) :
    Summable (fun n : ℤ => waveSeriesD u k n x) := by
  obtain ⟨b,hxb,hb⟩ := exists_between hx
  exact .of_norm_bounded (h.derivBound ⟨(norm_nonneg _).trans_lt hxb, hb⟩)
    (waveSeriesD_bound hxb.le u k)

theorem Converges.hasFDerivAt (h : Converges R u k) (hx : ‖x‖ < R) :
    HasFDerivAt (waveSeries u k) (∑' n : ℤ, waveSeriesD u k n x) x := by
  obtain ⟨b,hxb,hb⟩ := exists_between hx
  have hx' := mem_ball_zero_iff.mpr hxb
  exact hasFDerivAt_tsum_of_isPreconnected
    (f := fun (n : ℤ) (y : ℂ) => u n * wave (n + k) y) (f' := waveSeriesD u k)
    (h.derivBound ⟨(norm_nonneg _).trans_lt hxb, hb⟩) isOpen_ball
    (convex_ball (0 : ℂ) b).isPreconnected
    (fun n y _ => (wave_differentiable (n+k) y).hasFDerivAt.const_mul (u n))
    (fun n _ hy => waveSeriesD_bound (mem_ball_zero_iff.mp hy).le u k n)
    hx' (h.summable hx) hx'

theorem Converges.differentiableOn (h : Converges R u k) :
    DifferentiableOn ℝ (waveSeries u k) (ball 0 R) :=
  fun _ hx => (h.hasFDerivAt (mem_ball_zero_iff.mp hx)).differentiableAt.differentiableWithinAt

theorem Converges.fderiv_apply (h : Converges R u k) (hx : ‖x‖ < R) (e : ℂ) :
    fderiv ℝ (waveSeries u k) x e =
      lowerFactor e * waveSeries u (k - 1) x + upperFactor e * waveSeries u (k + 1) x := by
  rw [(h.hasFDerivAt hx).fderiv]
  change (ContinuousLinearMap.apply ℝ ℂ e) (∑' n : ℤ, waveSeriesD u k n x) = _
  rw [ContinuousLinearMap.map_tsum _ (h.summableD hx)]
  unfold waveSeries
  rw [← tsum_mul_left, ← tsum_mul_left,
    ← ((h.prev.summable hx).mul_left (lowerFactor e)).tsum_add
      ((h.next.summable hx).mul_left (upperFactor e))]
  apply tsum_congr
  intro n
  change (waveSeriesD u k n x) e = _
  rw [waveSeriesD, smul_apply, smul_eq_mul, wave_fderiv_apply, ← add_sub_assoc, ← add_assoc]
  ring

theorem Converges.contDiffOn (h : Converges R u k) (m : ℕ) :
    ContDiffOn ℝ m (waveSeries u k) (ball 0 R) := by
  induction m generalizing k with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact h.differentiableOn.continuousOn
  | succ m ih =>
    rw [Nat.cast_succ]
    apply contDiffOn_succ_of_fderiv_apply h.differentiableOn (by simp)
    intro e
    apply (((contDiffOn_const (c := lowerFactor e)).mul (ih h.prev)).add
      ((contDiffOn_const (c := upperFactor e)).mul (ih h.next))).congr
    intro y hy
    rw [fderivWithin_of_isOpen isOpen_ball hy]
    exact h.fderiv_apply (mem_ball_zero_iff.mp hy) e

theorem Converges.second (h : Converges R u k) (hx : ‖x‖ < R) (e : ℂ) :
    FPW.second (waveSeries u k) e x =
      lowerFactor e * (lowerFactor e * waveSeries u (k - 1 - 1) x +
        upperFactor e * waveSeries u k x) +
      upperFactor e * (lowerFactor e * waveSeries u k x +
        upperFactor e * waveSeries u (k + 1 + 1) x) := by
  have he : (fun y => fderiv ℝ (waveSeries u k) y e) =ᶠ[𝓝 x] fun y =>
      lowerFactor e * waveSeries u (k - 1) y + upperFactor e * waveSeries u (k + 1) y := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)] with y hy
    exact h.fderiv_apply (mem_ball_zero_iff.mp hy) e
  have hl := ((h.prev.hasFDerivAt hx).differentiableAt.hasFDerivAt).const_mul (lowerFactor e)
  have hu := ((h.next.hasFDerivAt hx).differentiableAt.hasFDerivAt).const_mul (upperFactor e)
  unfold FPW.second
  rw [he.fderiv_eq]
  have hd := hl.add hu
  change fderiv ℝ ((fun y => lowerFactor e * waveSeries u (k - 1) y) +
    (fun y => upperFactor e * waveSeries u (k + 1) y)) x e = _
  rw [hd.fderiv, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, h.prev.fderiv_apply hx, h.next.fderiv_apply hx, sub_add_cancel, add_sub_cancel_right]

theorem Converges.helmholtz (h : Converges R u k) : Helmholtz 1 (waveSeries u k) (ball 0 R) := by
  refine ⟨by simpa only [Nat.cast_ofNat] using h.contDiffOn 2, ?_⟩
  intro y hy
  rw [h.second (mem_ball_zero_iff.mp hy), h.second (mem_ball_zero_iff.mp hy)]
  have hl : lowerFactor Complex.I = 1 / 2 := by
    unfold lowerFactor
    linear_combination -(1 / 2) * Complex.I_sq
  have hu : upperFactor Complex.I = -1 / 2 := by
    rw [upperFactor, Complex.star_def, Complex.conj_I]
    linear_combination (1 / 2) * Complex.I_sq
  rw [hl, hu, lowerFactor, upperFactor, star_one, Complex.ofReal_one]
  linear_combination (1 / 4) * (waveSeries u (k - 1 - 1) y +
    2 * waveSeries u k y + waveSeries u (k + 1 + 1) y) * Complex.I_sq

end FPW.RegularInput
