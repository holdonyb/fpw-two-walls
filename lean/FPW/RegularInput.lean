import FPW.PhysicalReduction
import FPW.BesselAsymptotic
import FPW.BesselRegular
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.CauchyIntegral
noncomputable section
namespace FPW.RegularInput
open Set Filter Metric BoundedContinuousFunction
open scoped Topology
abbrev V := ℤ →ᵇ ℂ

/-- A two-sided bounded complex sequence. The regular field represented by it
has n-th coefficient v(n) J_{|n|}(r) / besselLeading |n| A on 0 ≤ r < A. -/
def pack (f : ℤ → ℂ) {C : ℝ} (hf : ∀ i, ‖f i‖ ≤ C) : V :=
  BoundedContinuousFunction.mkOfBound ⟨f,continuous_of_discreteTopology⟩ (C+C)
    fun i j => (dist_le_norm_add_norm (f i) (f j)).trans (add_le_add (hf i) (hf j))

theorem pack_apply {f : ℤ → ℂ} {C : ℝ} (h : ∀ i, ‖f i‖ ≤ C) (n : ℤ) :
    pack f h n = f n := rfl

def basis (n : ℤ) : V :=
  pack (fun j => if j = n then 1 else 0) (C := 1) (by
    intro j
    split <;> simp)

theorem basis_apply (n j : ℤ) : basis n j = if j = n then 1 else 0 := rfl

theorem basis_norm (n : ℤ) : ‖basis n‖ ≤ 1 :=
  (BoundedContinuousFunction.norm_le zero_le_one).mpr fun j => by
    rw [basis_apply]
    split <;> simp

theorem summable_bilateral {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    Summable (fun n : ℤ => r ^ n.natAbs) := by
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor <;> simpa only [Int.natAbs_neg,Int.natAbs_natCast] using
    (summable_geometric_of_lt_one hr hr')

/-- Rotation simultaneously of the shape and the effective incident field. -/
def phase (α : ℝ) (n : ℤ) : ℂ := Complex.exp (Complex.I * ((1 : ℂ) - n) * α)

theorem phase_norm (α : ℝ) (n : ℤ) : ‖phase α n‖ = 1 := by
  simp [phase,Complex.norm_exp,Complex.mul_re,Complex.mul_im]

def rotation (α : ℝ) : V →L[ℝ] V :=
  (⟨⟨fun v => pack (fun n => phase α n * v n) (C := ‖v‖) (fun n => by
    rw [norm_mul,phase_norm,one_mul]
    exact norm_coe_le_norm v n), by
      intro f g
      apply BoundedContinuousFunction.ext
      intro n
      change phase α n * (f n + g n) = phase α n * f n + phase α n * g n
      rw [mul_add]⟩, by
        intro a x
        apply BoundedContinuousFunction.ext
        intro n
        change phase α n * (a • x n) = a • (phase α n * x n)
        rw [mul_smul_comm]⟩ : V →ₗ[ℝ] V).mkContinuous 1 (by
          intro v
          rw [one_mul]
          apply (BoundedContinuousFunction.norm_le (norm_nonneg v)).mpr
          intro n
          change ‖phase α n * v n‖ ≤ ‖v‖
          rw [norm_mul,phase_norm,one_mul]
          exact norm_coe_le_norm v n)

theorem rotation_apply (α : ℝ) (v : V) (n : ℤ) :
    rotation α v n = phase α n * v n := rfl

theorem rotation_zero (v : V) : rotation 0 v = v := by
  ext n
  simp only [rotation_apply,phase,Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_mul]

def orbitTerm (v : V) (n : ℤ) (z : ℂ) : V :=
  (Complex.exp (Complex.I * (1 - (n : ℂ)) * z) * v n) • basis n

theorem orbitMajorant {R C d : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    {v : V} (hv : ∀ n : ℤ, ‖v n‖ ≤ C * R^n.natAbs)
    (n : ℤ) {z : ℂ} (hz : ‖z‖ ≤ d) :
    ‖orbitTerm v n z‖ ≤ Real.exp d * C * (Real.exp d * R)^n.natAbs := by
  have hn : ‖(n : ℂ)‖ = (n.natAbs : ℝ) := by
    rw [Complex.norm_intCast]
    cases n <;> simp
    rename_i m
    rw [abs_of_nonpos (show (-1:ℝ) + -(m:ℝ) ≤ 0 by linarith [Nat.cast_nonneg (α := ℝ) m])]
    ring
  have h₁ : ‖Complex.I * (1 - (n : ℂ)) * z‖ ≤ d + n.natAbs * d := by
    rw [norm_mul,norm_mul,Complex.norm_I,one_mul]
    have hu := norm_sub_le (1 : ℂ) (n : ℂ)
    rw [norm_one,hn] at hu
    calc
      _ ≤ (1+(n.natAbs:ℝ))*d := mul_le_mul hu hz (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hx := (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr h₁)
  rw [Real.exp_add,Real.exp_nat_mul] at hx
  rw [orbitTerm,norm_smul,norm_mul]
  calc
    _ ≤ (Real.exp d * Real.exp d ^ n.natAbs) * (C * R ^ n.natAbs) * 1 :=
      mul_le_mul (mul_le_mul hx (hv n) (norm_nonneg _) (by positivity))
        (basis_norm n) (norm_nonneg _) (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- An exponential tail, with any strictly positive bandwidth, suffices. -/
theorem rotation_analytic {R C : ℝ} (hR : 0 ≤ R) (hR' : R < 1)
    (hC : 0 ≤ C) {v : V} (hv : ∀ n : ℤ, ‖v n‖ ≤ C * R^n.natAbs) :
    AnalyticAt ℝ (fun α => rotation α v) 0 := by
  have ht : ContinuousAt (fun d => Real.exp d * R) 0 := by fun_prop
  obtain ⟨d,hd,hdr⟩ : ∃ d : ℝ, 0 < d ∧ Real.exp d * R < 1 := by
    have hlt : ∀ᶠ d : ℝ in 𝓝 0, Real.exp d * R < 1 :=
      ht.eventually (gt_mem_nhds (by simpa using hR' :
        (fun d => Real.exp d * R) 0 < 1))
    exact ((eventually_mem_nhdsWithin.and (hlt.filter_mono nhdsWithin_le_nhds)) :
      ∀ᶠ d in 𝓝[>] (0:ℝ), d ∈ Ioi 0 ∧ Real.exp d * R < 1).exists
  have hsum := (summable_bilateral (by positivity) hdr).mul_left (Real.exp d * C)
  have hc := Complex.differentiableOn_tsum_of_summable_norm (F := orbitTerm v)
    (U := ball (0:ℂ) d) hsum (fun n => by unfold orbitTerm; fun_prop) isOpen_ball
    (fun n z hz => orbitMajorant hC hR hv n (mem_ball_zero_iff.mp hz).le)
  have ha := hc.analyticOnNhd isOpen_ball 0 (mem_ball_self hd)
  have hb : AnalyticAt ℝ (fun α : ℝ => ∑' n, orbitTerm v n α) 0 :=
    (ha.restrictScalars (𝕜 := ℝ)).comp_of_eq (Complex.ofRealCLM.analyticAt _) (by simp)
  apply hb.congr
  filter_upwards [ball_mem_nhds (0:ℝ) hd] with α hα
  have hr : ‖(α:ℂ)‖ ≤ d := by
    rw [Complex.norm_real]
    exact (mem_ball_zero_iff.mp hα).le
  have hs : Summable (fun n => orbitTerm v n α) :=
    .of_norm_bounded hsum (fun n => orbitMajorant hC hR hv n hr)
  apply BoundedContinuousFunction.ext
  intro j
  change evalCLM ℂ j (∑' n, orbitTerm v n α) = _
  rw [ContinuousLinearMap.map_tsum _ hs, tsum_eq_single j]
  · change orbitTerm v j α j = rotation α v j
    simp [orbitTerm,basis_apply,rotation_apply,phase]
  · intro n hn
    change orbitTerm v n α j = 0
    simp [orbitTerm,basis_apply,Ne.symm hn]
end FPW.RegularInput
