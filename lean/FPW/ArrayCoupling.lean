import FPW.ArrayInput
import FPW.HankelOrders

/-! Exact finite-array feedback with the RMS normalization implemented by
two inverse scalings on the common trace space. -/
noncomputable section
namespace FPW.RegularInput
open Set Filter Metric HankelArray RegularFourier ModeBanach
open scoped Topology Real NNReal

variable {A M : ℝ} {N : ℕ}

open scoped Classical in
def fullK (A M : ℝ) (N : ℕ) : Traces N →L[ℝ] V :=
  if h : Usable M A N then h.K else 0

open scoped Classical in
def freeState (A M : ℝ) (N : ℕ) : V :=
  if h : Usable M A N then h.state else 0

def couplingBound (A M : ℝ) := (Usable.mapBound M A).toNNReal

def focusBound (A : ℝ) : ℝ := evalConstant (9/2*A) * (2 / √(2/π))

def couplingError (A M : ℝ) (N : ℕ) : ℝ :=
  evalConstant (9/2*A) * focusBackgroundError M (9/2*A) N

theorem error_tendsto (A M : ℝ) : Tendsto (couplingError A M) atTop (𝓝 0) := by
  change Tendsto (fun n => evalConstant (9/2*A) * focusBackgroundError M (9/2*A) n) atTop (𝓝 0)
  simpa only [mul_zero] using
    (focusBackgroundError_tendsto M (9/2*A)).const_mul (evalConstant (9/2*A))

theorem usable_K (h : Usable M A N) : fullK A M N = h.K := dif_pos h
theorem usable_free (h : Usable M A N) : freeState A M N = h.state := dif_pos h

theorem feedback_norm (h : Usable M A N) : ‖fullK A M N‖ ≤ (couplingBound A M : ℝ) := by
  rw [usable_K h, couplingBound, Real.coe_toNNReal _ h.bound_nonneg]
  exact h.K_bound

theorem free_estimate (hM : 0 < M) (hA : 0 < A) :
    ∀ᶠ N : ℕ in atTop, dist (freeState A M N) (base (4*A)) ≤
      focusBound A / M + couplingError A M N := by
  filter_upwards [eventually_usable hM hA, eventually_focusArrayFree_bound hM (9/2*A)]
    with N h hb
  rw [usable_free h,focusBound,couplingError,mul_div_assoc,← mul_add]
  exact h.free_norm hb

/-- An observation convention and no assumptions about the exterior solution. -/
structure Coordinates (w : WallProblem V) : Prop where
  incident : w.J = (evaluate (4*w.A)).restrictScalars ℝ
  base_input : w.v₀ = base (4*w.A)
  orbit : w.rot = fun α => (rotation α).toLinearMap

def Samples (w : WallProblem V) (M : ℝ) (N : ℕ) (P : Space → V →L[ℝ] Traces N) :=
  ∀ g ∈ closedBall (0 : Space) w.gRadius, ∀ v ∈ ball w.v₀ w.vRadius,
    EqOn (Usable.traceMap M N (P g v)) (w.σ g v) (frontier (microArray M N))

variable {w : WallProblem V}

theorem array_laws {m : ℕ} {P : Space → V →L[ℝ] Traces N}
    (hc : Coordinates w) (h : Usable m w.A N) (hp : Samples w m N P) :
    Nonempty (w.ArrayLaws m N (fullK w.A m N) P (freeState w.A m N)) := by
  rw [usable_K h,usable_free h]
  refine ⟨⟨focusLambda m N, focusLambda_ne_zero h.ready.pos N, h.planeTrace,
    Usable.traceMap m N, Usable.fieldMap m N, ?_, ?_, h.plane_value, hp, ?_, ?_, ?_, ?_⟩⟩
  · intro y
    obtain ⟨G,hG⟩ := focusArrayMap_outgoing m y
    exact ⟨_,hG.smul ((√(N:ℝ)):ℂ)⟩
  · intro y x hx
    change ((√(N:ℝ)):ℂ) * (focusArrayMap m N y x) =
      -(((√(N:ℝ)):ℂ) * focusArrayBoundary m N y x)
    rw [focusArrayMap_trace m y x hx, mul_neg]
  · rw [hc.incident]
    exact h.K_value
  · rw [hc.incident]
    exact h.free_value
  · rw [hc.orbit]
    exact encoded_rotation h.safe h.rawFree
  · rw [hc.orbit]
    exact h.K_rotation

/-- At this point the entire microdisk construction has been discharged.
The remaining feedback estimates are solely central-source sampling. -/
theorem with_array {c : ℝ} {H : ℕ → ℂ}
    (hw : w.LocalLaws) (hc : Coordinates w) (ht : Transfer w.L w.b c H)
    (hΦ : AnalyticAt ℝ w.Φ (0,w.v₀)) (hbase : w.Φ (0,w.v₀) = 0)
    (hd : DirectionalFormula w.L w.b c H (weight w.s) w.Φ w.v₀)
    {P : ℕ → (N : ℕ) → Space → V →L[ℝ] Traces N} {C : ℕ → ℝ≥0}
    (hp : ∀ᶠ M : ℕ in atTop, ∀ᶠ N in atTop,
      Samples w M N (P M N) ∧
      (∀ g ∈ closedBall (0 : Space) w.gRadius, ‖P M N g‖ ≤ (feedbackRate (C M) N : ℝ)) ∧
      LipschitzOnWith (feedbackRate (C M) N) (P M N) (closedBall (0 : Space) w.gRadius)) :
    AllParameterCounterexamples := by
  have hA := (hw.a_pos.trans hw.ab).trans_le hw.bA
  refine WallProblem.physical_reduction
    (Y := Traces) (K := fun M : ℕ => fullK w.A M) (F := fun M : ℕ => freeState w.A M)
    (P := P) (B := fun M : ℕ => couplingBound w.A M) (C := C)
    (e := fun M : ℕ => couplingError w.A M) (C₀ := focusBound w.A)
    hw ht hΦ hbase hd (Eventually.of_forall (fun _ => error_tendsto _ _)) ?_ ?_
  · filter_upwards [hp,eventually_gt_atTop 0] with M hM hpos
    have hpos' : (0:ℝ) < M := by exact_mod_cast hpos
    filter_upwards [hM,eventually_usable hpos' hA,free_estimate hpos' hA] with N h h₁ h₂
    exact ⟨feedback_norm h₁,h.2.1,h.2.2, by rw [hc.base_input]; exact h₂⟩
  · filter_upwards [hp,eventually_gt_atTop 0] with M hM hpos
    have hpos' : (0:ℝ) < M := by exact_mod_cast hpos
    filter_upwards [hM,eventually_usable hpos' hA] with N h h₁
    exact array_laws hc h₁ h.1

end FPW.RegularInput
