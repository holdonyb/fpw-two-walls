import FPW.RegularEncoding
import FPW.FocusWall

noncomputable section
namespace FPW.RegularInput
open Set Filter Metric HankelArray RegularFourier MeasureTheory AddCircle
open scoped Topology Real NNReal
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

variable {A M : ℝ} {N : ℕ}


def vOne (A : ℝ) : onBall A := ⟨besselV0,besselV0_helmholtz _⟩

theorem vOne_circle {r : ℝ} (hr : 0 < r) :
    circleTrace besselV0 r = (besselJ 1 r : ℂ) • (fourier (1:ℤ) : AddCircle (2*π) → ℂ) := by
  funext t
  induction t using QuotientAddGroup.induction_on with
  | _ θ =>
    rw [circleTrace_real,Pi.smul_apply,smul_eq_mul,fourier_osc]
    change besselV0 ((r:ℂ) * oscExp θ) = _
    have h : ‖(r:ℂ) * oscExp θ‖ = r := by
      rw [norm_mul,norm_oscExp,mul_one,Complex.norm_of_nonneg hr.le]
    rw [besselV0,h,besselJ_one_eq,Int.cast_one,one_mul]
    rw [div_eq_iff (Complex.ofReal_ne_zero.mpr hr.ne')]
    ring

theorem encode_base (hA : 0 < A) : encode hA (vOne A) = base (4*A) := by
  apply BoundedContinuousFunction.ext
  intro n
  obtain ⟨r,hr,hj⟩ := coeff_pos_test hA n
  have hc := coeff_eq_besselJ (regular (vOne A)) n hr
  change coeff besselV0 n r = _ at hc
  rw [coeff_eq_fourierCoeff,vOne_circle hr.1,fourierCoeff.const_smul,fourierCoeff_fourier,
    smul_eq_mul] at hc
  rw [encoded_coeff,base,BoundedContinuousFunction.smul_apply,smul_eq_mul,basis_apply]
  by_cases h : n = 1
  · subst n
    rw [Pi.single_eq_same,mul_one] at hc
    rw [if_pos rfl, mul_one,show scalar (vOne A).val (5*A) 1 = 1 from
      mul_right_cancel₀ hj (by rw [one_mul,← hc];rfl),one_mul]
    rfl
  · rw [Pi.single_eq_of_ne h,mul_zero] at hc
    rw [if_neg h,mul_zero,(mul_eq_zero.mp hc.symm).resolve_right hj,zero_mul]

structure Usable (M A : ℝ) (N : ℕ) : Prop where
  ready : Ready M N
  sep : FocusSeparation M (5*A) N
  safe : 0 < A

theorem eventually_usable (hM : 0 < M) (hA : 0 < A) :
    ∀ᶠ N in atTop, Usable M A N := by
  filter_upwards [eventually_ready hM,eventually_focusSeparation hM (5*A)] with N h hs
  exact ⟨h,hs,hA⟩

namespace Usable
variable (h : Usable M A N)

def rawMap (h : Usable M A N) : Traces N →ₗ[ℂ] onBall A :=
  (focusArrayMap M N).codRestrict (onBall A) fun y =>
    (focusArrayResponse_helmholtz h.sep (by linarith [h.safe]) y).mono
      (ball_subset_ball (by linarith))

def rawFree (h : Usable M A N) : onBall A := ⟨focusArrayFree h.ready.pos N,
  (focusArrayFree_helmholtz h.ready.pos h.sep (by linarith [h.safe])).mono
    (ball_subset_ball (by linarith))⟩

def fieldMap (M : ℝ) (N : ℕ) : Traces N →ₗ[ℂ] Field :=
  ((√(N:ℝ)):ℂ) • focusArrayMap M N

def traceMap (M : ℝ) (N : ℕ) : Traces N →ₗ[ℂ] Field :=
  ((√(N:ℝ)):ℂ) • focusArrayBoundary M N

def planeTrace (h : Usable M A N) : Traces N :=
  ((√(N:ℝ)):ℂ)⁻¹ • (planeSampleBound h.ready.pos N).tr

def state (h : Usable M A N) : V := encode h.safe h.rawFree

def scaledMap (h : Usable M A N) : Traces N →ₗ[ℂ] onBall A :=
  ((√(N:ℝ)):ℂ) • h.rawMap

def mapBound (M A : ℝ) := evalConstant (9/2*A) * focusArrayConstant M (5*A)

include h

theorem sqrt_ne : ((√(N:ℝ)):ℂ) ≠ 0 := by
  have hp := h.ready.count
  exact Complex.ofReal_ne_zero.mpr (by positivity)

theorem bound_nonneg : 0 ≤ mapBound M A := by
  have hp := h.safe
  exact mul_nonneg (evalConstant_pos (by positivity)).le
    (focusArrayConstant_nonneg h.ready.pos (by positivity))

theorem scaled_norm (y : Traces N) : ‖encode h.safe (h.scaledMap y)‖ ≤ mapBound M A * ‖y‖ := by
  rw [mapBound,mul_assoc]
  apply encoded_norm
  intro x hx
  have hp := h.safe
  have hn := h.ready.count
  have hs : 0 < √(N:ℝ) := by positivity
  have hx' := mem_closedBall_zero_iff.mp hx
  change ‖((√(N:ℝ)):ℂ) * focusArrayResponse M N y x‖ ≤ _
  rw [norm_mul,Complex.norm_of_nonneg hs.le]
  calc
    _ ≤ √(N:ℝ) * (focusArrayConstant M (5*A) / √(N:ℝ) * ‖y‖) :=
      mul_le_mul_of_nonneg_left (focusArrayResponse_bound h.ready h.sep y (by linarith)) hs.le
    _ = _ := by field_simp

def K (h : Usable M A N) : Traces N →L[ℝ] V :=
  (((encode h.safe).comp h.scaledMap).restrictScalars ℝ).mkContinuous (mapBound M A)
    (h.scaled_norm)

theorem K_bound : ‖h.K‖ ≤ mapBound M A := h.K.opNorm_le_bound h.bound_nonneg h.scaled_norm

theorem K_rotation (y : Traces N) : AnalyticAt ℝ (fun α => rotation α (h.K y)) 0 :=
  encoded_rotation h.safe (h.scaledMap y)

theorem K_value (y : Traces N) :
    EqOn (evaluate (4*A) (h.K y)) (fieldMap M N y) (closedBall 0 (2*A)) := by
  intro x hx
  exact evaluate_encode h.safe (h.scaledMap y)
    ((mem_closedBall_zero_iff.mp hx).trans_lt (by linarith [h.safe]))

theorem free_value : EqOn (focusLambda M N • evaluate (4*A) h.state)
    (planeWave 1 1 + fieldMap M N h.planeTrace) (closedBall 0 (2*A)) := by
  have ht : fieldMap M N h.planeTrace = focusArrayMap M N (planeSampleBound h.ready.pos N).tr := by
    rw [fieldMap,planeTrace,LinearMap.smul_apply,map_smul,smul_inv_smul₀ h.sqrt_ne]
  rw [ht,← focusArrayFree_scale h.ready.pos N]
  intro x hx
  exact congrArg (fun z : ℂ => focusLambda M N • z) (evaluate_encode h.safe h.rawFree
    ((mem_closedBall_zero_iff.mp hx).trans_lt (by linarith [h.safe])))

theorem free_norm {B : ℝ} (hb : ∀ X, ‖X‖ ≤ 9/2*A →
    ‖focusArrayFree h.ready.pos N X - besselV0 X‖ ≤ B) :
    dist h.state (base (4*A)) ≤ evalConstant (9/2*A) * B := by
  rw [dist_eq_norm, ← encode_base h.safe, state, ← map_sub]
  exact encoded_norm h.safe (fun x hx => hb x (mem_closedBall_zero_iff.mp hx))

theorem plane_value :
    EqOn (traceMap M N h.planeTrace) (planeWave 1 1) (frontier (microArray M N)) := by
  rw [traceMap,planeTrace,LinearMap.smul_apply,map_smul,smul_inv_smul₀ h.sqrt_ne]
  exact focusArrayBoundary_plane h.ready

end Usable
end FPW.RegularInput
