import FPW.Nicholson

/-!
The symmetric square of the reduced Bessel equation y'' + (1 + A/r²)y = 0.
The absence of any oscillatory mode at infinity determines all three moments.
-/

namespace FPW.Nicholson

open Real Set Filter
open scoped Topology

/-- The first three quadratic moments for y = √r H and its derivative. -/
structure Transport (A c : ℝ) (X Y Z : ℝ → ℝ) : Prop where
  dx : ∀ r > 0, HasDerivAt X (2 * Y r) r
  dy : ∀ r > 0, HasDerivAt Y (Z r - (1 + A / r^2) * X r) r
  dz : ∀ r > 0, HasDerivAt Z (-2 * (1 + A / r^2) * Y r) r
  xlim : Tendsto X atTop (𝓝 c)
  ylim : Tendsto Y atTop (𝓝 0)
  zlim : Tendsto Z atTop (𝓝 c)

namespace Transport

variable {A c : ℝ} {X Y Z U V W : ℝ → ℝ}

theorem sub (h : Transport A c X Y Z) (j : Transport A c U V W) :
    Transport A 0 (X-U) (Y-V) (Z-W) where
  dx r hr := by
    convert! (h.dx r hr).sub (j.dx r hr) using 1
    simp only [Pi.sub_apply]
    ring
  dy r hr := by
    convert! (h.dy r hr).sub (j.dy r hr) using 1
    simp only [Pi.sub_apply]
    ring
  dz r hr := by
    convert! (h.dz r hr).sub (j.dz r hr) using 1
    simp only [Pi.sub_apply]
    ring
  xlim := by simpa only [sub_self] using! h.xlim.sub j.xlim
  ylim := by simpa only [sub_self] using! h.ylim.sub j.ylim
  zlim := by simpa only [sub_self] using! h.zlim.sub j.zlim

private noncomputable def energy (A : ℝ) (X Y Z : ℝ → ℝ) (r : ℝ) : ℝ :=
  exp (-(A^2 + 1) / r) * (X r ^ 2 + 2 * Y r ^ 2 + Z r ^ 2)

private theorem energy_deriv (h : Transport A c X Y Z) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (energy A X Y Z)
      (exp (-(A^2+1)/r) / r^2 *
        ((A * X r - Y r)^2 + (X r - A * Y r)^2 +
         (A * Z r - Y r)^2 + (Z r - A * Y r)^2)) r := by
  have he := ((hasDerivAt_const r (-(A^2+1))).div (hasDerivAt_id' r) hr.ne').exp
  have hq := (((h.dx r hr).pow 2).add (((h.dy r hr).pow 2).const_mul 2)).add
    ((h.dz r hr).pow 2)
  unfold energy
  convert! he.mul hq using 1
  simp only [Pi.div_apply, Pi.pow_apply, Pi.add_apply, Nat.cast_ofNat, Nat.reduceSub]
  field_simp
  ring

private theorem energy_mono (h : Transport A c X Y Z) :
    MonotoneOn (energy A X Y Z) (Ioi 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
    (fun r hr => (h.energy_deriv r hr).continuousAt.continuousWithinAt)
    (fun r hr => (h.energy_deriv r (interior_subset hr)).differentiableAt.differentiableWithinAt)
  intro r hr
  rw [(h.energy_deriv r (interior_subset hr)).deriv]
  positivity

/-- A quadratic, nonnegative increasing energy with limit zero is identically zero. -/
theorem zero (h : Transport A 0 X Y Z) {r : ℝ} (hr : 0 < r) : X r = 0 := by
  have he : Tendsto (energy A X Y Z) atTop (𝓝 0) := by
    have hw := ((tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop).const_div_atTop (-(A^2+1))).rexp
    have hq := ((h.xlim.pow 2).add ((h.ylim.pow 2).const_mul 2)).add (h.zlim.pow 2)
    simpa only [energy, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] using! hw.mul hq
  have hle : energy A X Y Z r ≤ 0 := by
    apply ge_of_tendsto he
    filter_upwards [eventually_ge_atTop r] with t ht
    exact h.energy_mono hr (hr.trans_le ht) ht
  by_contra hn
  have hp : 0 < energy A X Y Z r := by
    unfold energy
    exact mul_pos (exp_pos _) (add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hn) (by positivity)) (sq_nonneg _))
  exact hp.not_ge hle

theorem unique (h : Transport A c X Y Z) (j : Transport A c U V W)
    {r : ℝ} (hr : 0 < r) : X r = U r :=
  sub_eq_zero.mp ((h.sub j).zero hr)

end Transport

end FPW.Nicholson
