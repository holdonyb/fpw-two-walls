import FPW.NicholsonBoundary
import FPW.NicholsonHankel

/-!
Nicholson's identity derived from the radial Bessel equation and outgoing
normalization. The proof does not assume an integral identity, a Wronskian,
nonvanishing, regularity at zero, or a large-order asymptotic.
-/
namespace FPW.Nicholson

open Real Set MeasureTheory Filter
open scoped Topology

noncomputable def intX (n : ℕ) (r : ℝ) : ℝ := avg (w n) r
noncomputable def intY (n : ℕ) (r : ℝ) : ℝ := -avg (v₁ n) r / (2*r)
noncomputable def intZ (n : ℕ) (r : ℝ) : ℝ := avg (w n) r +
  (2 * avg (v₁ n) r + avg (v₂ n) r + 2*potential n * avg (w n) r) / (2*r^2)

private theorem intX_deriv (n : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (intX n) (2*intY n r) r := by
  unfold intX intY
  convert! avg_w_deriv n hr using 1
  ring

private theorem intY_deriv (n : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (intY n) (intZ n r - (1 + potential n / r^2) * intX n r) r := by
  have hd := (avg_v₁_deriv n hr).neg.div ((hasDerivAt_id' r).const_mul 2)
    (mul_pos two_pos hr).ne'
  unfold intY intX intZ
  convert! hd using 1
  simp only [Pi.neg_apply]
  field_simp
  ring

private theorem intZ_deriv (n : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (intZ n) (-2 * (1 + potential n / r^2) * intY n r) r := by
  have hnum := (((avg_v₁_deriv n hr).const_mul 2).add (avg_v₂_deriv n hr)).add
    ((avg_w_deriv n hr).const_mul (2*potential n))
  have hden : HasDerivAt (fun t : ℝ => 2*t^2) (4*r) r := by
    convert! ((hasDerivAt_id' r).pow 2).const_mul 2 using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have hd := (avg_w_deriv n hr).add (hnum.div hden (by positivity))
  have h₃ : avg (v₃ n) r =
      -((4*potential n)*avg (w n) r + (6+4*potential n+4*r^2)*avg (v₁ n) r +
        6*avg (v₂ n) r) := by linarith only [avg_recurrence n hr]
  unfold intZ intY
  convert! hd using 1
  simp only [Pi.add_apply, h₃]
  field_simp
  ring

private theorem intX_limit (n : ℕ) : Tendsto (intX n) atTop (𝓝 (π/4)) := by
  simpa only [w_zero, mul_one] using! avg_limit (w_cont n) (w_slow n)

private theorem intY_limit (n : ℕ) : Tendsto (intY n) atTop (𝓝 0) := by
  have h := avg_limit (v₁_test n).cont (v₁_test n).growth
  exact h.neg.div_atTop (tendsto_const_nhds.pos_mul_atTop two_pos tendsto_id)

private theorem intZ_limit (n : ℕ) : Tendsto (intZ n) atTop (𝓝 (π/4)) := by
  have h₁ := avg_limit (v₁_test n).cont (v₁_test n).growth
  have h₂ := avg_limit (v₂_test n).cont (v₂_test n).growth
  have hn := ((h₁.const_mul 2).add h₂).add ((intX_limit n).const_mul (2*potential n))
  have hd : Tendsto (fun r : ℝ => 2 * r^2) atTop atTop :=
    tendsto_const_nhds.pos_mul_atTop two_pos (tendsto_pow_atTop (by decide : 2 ≠ 0))
  simpa only [add_zero] using! (intX_limit n).add (hn.div_atTop hd)

theorem integral_transport (n : ℕ) :
    Transport (potential n) (π/4) (intX n) (intY n) (intZ n) where
  dx _ hr := intX_deriv n hr
  dy _ hr := intY_deriv n hr
  dz _ hr := intZ_deriv n hr
  xlim := intX_limit n
  ylim := intY_limit n
  zlim := intZ_limit n

theorem Transport.scale {X Y Z : ℝ → ℝ} {A c : ℝ} (h : Transport A c X Y Z) (k : ℝ) :
    Transport A (k*c) (fun r => k*X r) (fun r => k*Y r) (fun r => k*Z r) where
  dx r hr := by convert! (h.dx r hr).const_mul k using 1; ring
  dy r hr := by convert! (h.dy r hr).const_mul k using 1; ring
  dz r hr := by convert! (h.dz r hr).const_mul k using 1; ring
  xlim := h.xlim.const_mul k
  ylim := by simpa only [mul_zero] using h.ylim.const_mul k
  zlim := h.zlim.const_mul k

/-- Nicholson's integral at any fixed positive radius and arbitrary natural
order, for every outgoing solution with the classical amplitude. -/
theorem OutgoingBessel.nicholson {n : ℕ} {H P : ℝ → ℂ} (h : OutgoingBessel n H P)
    {r : ℝ} (hr : 0 < r) :
    ‖H r‖ ^ 2 = (8 / π ^ 2) * ∫ t in Ioi 0, nicholsonIntegrand (macdonaldMoment 0) r n t := by
  have hm := (integral_transport n).scale (8/π^2)
  have hnorm : 8 / π^2 * (π/4) = 2/π := by
    have hp := pi_pos
    field_simp
    norm_num
  rw [hnorm] at hm
  have hq := h.transport.unique hm hr
  rw [wave_sq H hr, intX, avg_eq_nicholson n hr] at hq
  apply mul_left_cancel₀ hr.ne'
  rw [hq]
  ring

/-- The former Nicholson hypothesis follows from the ODE, amplitude and
Sommerfeld condition, simultaneously for every mode. -/
theorem formula_of_outgoing {H P : ℕ → ℝ → ℂ}
    (h : ∀ n, OutgoingBessel n (H n) (P n)) :
    NicholsonFormula (macdonaldMoment 0) H :=
  fun n _ hr => (h n).nicholson hr

theorem strictAnti_of_outgoing {H P : ℕ → ℝ → ℂ}
    (h : ∀ n, OutgoingBessel n (H n) (P n)) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    StrictAnti (fun n : ℕ => ‖H n b / H n a‖) :=
  (formula_of_outgoing h).strictAnti ha hab

theorem pair_ne_of_outgoing {H P : ℕ → ℝ → ℂ}
    (h : ∀ n, OutgoingBessel n (H n) (P n)) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (n : ℕ) :
    H (n+1) b / H (n+1) a ≠ star (H (n-1) b / H (n-1) a) :=
  (formula_of_outgoing h).pair_ne ha hab n

end FPW.Nicholson
