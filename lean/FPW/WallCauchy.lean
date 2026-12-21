import FPW.WallSolution
import FPW.StripTerminal

/-!
# Mixed terminal data and the implicit physical wall

Choose the cutoff and tilt before examining the incident data. The analytic
hypotheses on the boundary consist of one full outer trace and finitely many
scalar outer slopes. There is no analytic hypothesis on any interior column.
-/

noncomputable section

namespace FPW.WallSolution

open Filter Set Topology ModeBanach
open scoped NNReal

variable {L a b C d : ℝ} {s : ℕ} {R : ℕ → ℂ} {V : Type*}

/-- The choice of a uniform mixed inverse near the circular base. -/
structure Window (hL : 0 < L) (hs : 1 ≤ s) (a : ℝ) where
  K : ℕ
  α : ℝ
  pos : 0 < α
  admissible : ∀ᶠ g in 𝓝 (0 : Space),
    StripPacked.MixedAdmissible (length_pos hL) hs K pos a (shapeMap hL.le (s+1) g)

theorem window_exists (hL : 0 < L) (hs : 1 ≤ s) (a : ℝ) : Nonempty (Window hL hs a) := by
  obtain ⟨K, α, hα, r, hr, hb⟩ := StripPacked.cauchy_neighborhood (length_pos hL) hs a
  refine ⟨⟨K, α, hα, ?_⟩⟩
  filter_upwards [Metric.ball_mem_nhds (0 : Space) (by positivity : 0 < r/3)] with g hg
  apply hb
  rw [Metric.mem_ball, dist_zero_right] at hg
  exact (shapeMap_bound hL.le (s+1) g).trans_lt (by linarith)

variable {hL : 0 < L} {hs : 1 ≤ s}

def Window.field (w : Window hL hs a) (z : Space × V → StripEndpoint)
    (du : Space × V → ℤ → ℝ → ℂ) (p : Space × V) : StripPacked (2*L) :=
  StripPacked.cauchySolution (length_pos hL) hs w.K w.pos a
    (shapeMap hL.le (s+1) p.1) (z p)
    (StripPacked.slopeDatum (s+1) w.K (fun n => du p n (2*L)))

/-- The terminal slope for finitely many orders is approached from inside.
This condition involves no derivative at the sound-soft inner endpoint. -/
structure Terminal (L a : ℝ) (q K : ℕ) (g : Space) (z : StripEndpoint)
    (u du : ℤ → ℝ → ℂ) : Prop where
  physical : Physical L a q g u du
  value : StripPacked.endpoint q z = fun n => u n (2*L)
  left : ∀ n : ℤ, n.natAbs ≤ K → ContinuousWithinAt (du n) (Ioc 0 (2*L)) (2*L)

theorem Terminal.continuous {q K : ℕ} {g : Space} {z : StripEndpoint} {u du : ℤ → ℝ → ℂ}
    (h : Terminal L a q K g z u du) (n : ℤ) (hn : n.natAbs ≤ K) :
    ContinuousOn (du n) (Ioc 0 (2*L)) := by
  intro x hx
  rcases hx.2.eq_or_lt with he | hlt
  · rw [he]
    exact h.left n hn
  · exact (h.physical.equation n x ⟨hx.1, hlt⟩).continuousAt.continuousWithinAt

variable [NormedAddCommGroup V] [NormedSpace ℝ V] {v₀ : V}
  {z : Space × V → StripEndpoint} {u du : Space × V → ℤ → ℝ → ℂ}

theorem Window.field_analyticAt (w : Window hL hs a)
    (hz : AnalyticAt ℝ z (0,v₀))
    (hd : ∀ n : ℤ, n.natAbs ≤ w.K → AnalyticAt ℝ (fun p => du p n (2*L)) (0,v₀)) :
    AnalyticAt ℝ (w.field z du) (0,v₀) :=
  StripPacked.cauchySolution_finite_analyticAt (length_pos hL) hs w.K w.pos a
    (v := fun p n => du p n (2*L))
    (((shapeMap hL.le (s+1)).analyticAt _).comp
      ((ContinuousLinearMap.fst ℝ Space V).analyticAt (0,v₀))) hz hd w.admissible.self_of_nhds

omit [NormedSpace ℝ V] in
theorem Window.matches (w : Window hL hs a)
    (ht : ∀ᶠ p in 𝓝 ((0 : Space), v₀), Terminal L a (s+1) w.K p.1 (z p) (u p) (du p)) :
    ∀ᶠ p in 𝓝 ((0 : Space), v₀), Matches L a (s+1) p.1 (w.field z du p) (u p) (du p) := by
  have hf : Tendsto (fun p : Space × V => p.1) (𝓝 (0,v₀)) (𝓝 0) :=
    continuous_fst.continuousAt
  filter_upwards [ht, hf.eventually w.admissible] with p hp ha
  obtain ⟨M, hM⟩ := hp.physical.bounded
  have hdu : ∀ n, ∀ x ∈ Ioo 0 (2*L), HasDerivAt (du p n) (stripFreq n ^ 2 • u p n x -
      stripAngularProduct (stripPotential a (StripPacked.shapeCoeff (2*L) (s+1)
        (shapeMap hL.le (s+1) p.1))) (u p) n x) x := by
    rw [shapeMap_coeff]
    exact hp.physical.equation
  have hrec := StripPacked.cauchySolution_recover (length_pos hL) hs w.K w.pos a
    (shapeMap hL.le (s+1) p.1) (z p)
    (StripPacked.slopeDatum (s+1) w.K (fun n => du p n (2*L))) ha
    hp.physical.cont hM hp.value
    (fun n hn => StripPacked.endpoint_slopeDatum _ _ _ n hn)
    hp.continuous hp.physical.inner_zero hp.physical.deriv hdu
  exact ⟨hp.physical, hrec.2⟩

/-- Only the finite slopes selected by this window are tested. -/
theorem Window.implicit [CompleteSpace V] (h : Transfer L b C R) (w : Window h.gap hs a)
    (hd : d ≠ 0) (hz : AnalyticAt ℝ z (0,v₀))
    (hslope : ∀ n : ℤ, n.natAbs ≤ w.K → AnalyticAt ℝ (fun p => du p n (2*L)) (0,v₀))
    (ht : ∀ᶠ p in 𝓝 ((0 : Space), v₀), Terminal L a (s+1) w.K p.1 (z p) (u p) (du p))
    (hzero : ∀ j, u (0,v₀) j L = 0) (hne : (du (0,v₀) 1 L).re ≠ 0)
    (hdir : PhysicalDirections L b C d R (s+1) u v₀) :
    ∃ (G : V → Space) (r δ : ℝ) (k : ℝ≥0),
      Solved h.gap a d (s+1) v₀ (w.field z du) u du G r δ k :=
  implicit_of_physical h hs hd (w.field_analyticAt hz hslope) (w.matches ht) hzero hne hdir

/-- A convenient version when every fixed scalar outer slope is analytic.
Neither a common radius for these slopes nor a norm on the slope family is
required. The admissible cutoff and tilt are supplied by the proof. -/
theorem implicit_of_terminal [CompleteSpace V] (h : Transfer L b C R) (hs : 1 ≤ s)
    (hd : d ≠ 0) (hz : AnalyticAt ℝ z (0,v₀))
    (hslope : ∀ n : ℤ, AnalyticAt ℝ (fun p => du p n (2*L)) (0,v₀))
    (ht : ∀ᶠ p in 𝓝 ((0 : Space), v₀), Physical L a (s+1) p.1 (u p) (du p) ∧
      StripPacked.endpoint (s+1) (z p) = (fun n => u p n (2*L)) ∧
      ∀ n, ContinuousWithinAt (du p n) (Ioc 0 (2*L)) (2*L))
    (hzero : ∀ j, u (0,v₀) j L = 0) (hne : (du (0,v₀) 1 L).re ≠ 0)
    (hdir : PhysicalDirections L b C d R (s+1) u v₀) :
    ∃ (w : Window h.gap hs a) (G : V → Space) (r δ : ℝ) (k : ℝ≥0),
      Solved h.gap a d (s+1) v₀ (w.field z du) u du G r δ k := by
  obtain ⟨w⟩ := window_exists h.gap hs a
  refine ⟨w, w.implicit h hd hz (fun n _ => hslope n) ?_ hzero hne hdir⟩
  exact ht.mono fun _ hp => ⟨hp.1, hp.2.1, fun n _ => hp.2.2 n⟩

end FPW.WallSolution
