import FPW.WallEndpointShape
import FPW.WallModesODE
import FPW.WallVariation

/-!
# Identification of the endpoint algebra with physical angular traces

The Fourier convention is the one used by the genuine cylinder equation.
In particular the mode is integrated once with normalized angular measure.
-/

noncomputable section

namespace FPW
namespace EndpointAlg

open Set AddCircle
open scoped Real

local instance : Fact (0 < (2 : ℝ) * π) := ⟨by positivity⟩

variable {q : ℕ} [NeZero q]

theorem summable_circle (U : EndpointAlg q) :
    Summable (fun n : ℤ => coeff U n • (fourier n : C(LogTheta, ℂ))) := by
  apply Summable.of_norm
  simp only [norm_smul, fourier_norm, mul_one]
  exact summable_coeff U

def circle (U : EndpointAlg q) : C(LogTheta, ℂ) := ∑' n : ℤ, coeff U n • fourier n

theorem circle_apply (U : EndpointAlg q) (θ : ℝ) :
    circle U (θ : LogTheta) = eval q θ U := by
  have h := ContinuousMap.hasSum_apply (summable_circle U).hasSum (θ : LogTheta)
  rw [circle, ← h.tsum_eq, eval_apply]
  apply tsum_congr
  intro n
  rw [ContinuousMap.smul_apply, smul_eq_mul, RegularFourier.fourier_osc]
  rfl

theorem fourierCoeff_circle (U : EndpointAlg q) (n : ℤ) :
    fourierCoeff (circle U) n = coeff U n := by
  rw [← WallVariation.read_apply, circle, (WallVariation.read n).map_tsum (summable_circle U),
    tsum_eq_single n]
  · rw [map_smul, WallVariation.read_apply, fourierCoeff_fourier,
      Pi.single_eq_same, smul_eq_mul, mul_one]
  · intro j hj
    rw [map_smul, WallVariation.read_apply, fourierCoeff_fourier,
      Pi.single_eq_of_ne hj.symm, smul_zero]

theorem mean_eval (U : EndpointAlg q) (n : ℤ) :
    RegularFourier.mean n (fun θ => eval q θ U) = coeff U n := by
  rw [WallModes.mean_eq_fourierCoeff (Z := circle U) (circle_apply U), fourierCoeff_circle]

theorem ext_eval {U V : EndpointAlg q} (h : ∀ θ, eval q θ U = eval q θ V) : U = V := by
  apply ext
  intro n
  rw [← mean_eval, ← mean_eval, funext h]

theorem endpoint_mode (U : EndpointAlg q) {F : WallModes.Function2} {x : ℝ}
    (h : ∀ θ, eval q θ U = F x θ) :
    StripPacked.endpoint q (toEndpoint q U) = fun n => WallModes.mode F n x := by
  funext n
  change coeff U n = RegularFourier.mean n (F x)
  rw [← funext h, mean_eval]

theorem continuous_eval (U : EndpointAlg q) : Continuous (fun θ => eval q θ U) := by
  have he : (fun θ => eval q θ U) = (fun θ : ℝ => circle U (θ : LogTheta)) :=
    funext fun θ => (circle_apply U θ).symm
  rw [he]
  exact (circle U).continuous.comp (by fun_prop)

theorem eval_shapeMap {L : ℝ} (hL : 0 ≤ L) (q : ℕ) [NeZero q] (x a : ℝ)
    (g : ModeBanach.Space) (θ : ℝ) (hx : x ∈ Icc 0 (2*L)) :
    eval q θ (shape q (2*L) x a (WallSolution.shapeMap hL q g)) =
      WallSolution.point L a q g x θ := by
  rw [eval_shape q _ _ _ _ _ hx, WallSolution.shapeMap_coeff, WallSolution.point]

/-- The terminal trace is known by pointwise physical matching. -/
theorem terminal_of_eval {L a : ℝ} {K : ℕ} {g : ModeBanach.Space}
    {F : WallModes.Function2} {du : ℤ → ℝ → ℂ} (U : EndpointAlg q)
    (hphys : WallSolution.Physical L a q g (WallModes.mode F) du)
    (h : ∀ θ, eval q θ U = F (2*L) θ)
    (hleft : ∀ n : ℤ, n.natAbs ≤ K → ContinuousWithinAt (du n) (Ioc 0 (2*L)) (2*L)) :
    WallSolution.Terminal L a q K g (toEndpoint q U) (WallModes.mode F) du :=
  ⟨hphys, endpoint_mode U h, hleft⟩

end EndpointAlg
end FPW

end
