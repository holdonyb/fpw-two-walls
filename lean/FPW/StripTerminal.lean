import FPW.StripCauchy

/-!
# Finite terminal slopes for the mixed strip inverse
-/

noncomputable section

namespace FPW
namespace StripPacked

private theorem low_iff {j : ℤ} {K : ℕ} :
    j ∈ Finset.Icc (-(K : ℤ)) K ↔ j.natAbs ≤ K := by
  rw [Finset.mem_Icc, ← abs_le, ← Int.natCast_natAbs]
  exact_mod_cast Iff.rfl

/-- No regularity in the omitted high slopes is required. -/
def slopeDatum (q K : ℕ) (v : ℤ → ℂ) : StripEndpoint :=
  ∑ j ∈ Finset.Icc (-(K : ℤ)) K,
    lp.single (E := fun _ : ℤ => ℂ) 2 j (stripBracket j ^ q • v j)

theorem endpoint_slopeDatum (q K : ℕ) (v : ℤ → ℂ) (n : ℤ) (hn : n.natAbs ≤ K) :
    endpoint q (slopeDatum q K v) n = v n := by
  rw [endpoint, slopeDatum, lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single n]
  · rw [lp.single_apply_self, inv_smul_smul₀ (pow_pos (stripBracket_pos' n) q).ne']
  · intro j _ hj
    exact lp.single_apply_ne _ _ _ (Ne.symm hj)
  · exact fun h => (h (low_iff.mpr hn)).elim

private theorem fin_analyticAt {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {p : P} {f : ℤ → P → StripEndpoint} {S : Finset ℤ}
    (h : ∀ n ∈ S, AnalyticAt ℝ (f n) p) :
    AnalyticAt ℝ (fun y => ∑ n ∈ S, f n y) p := by
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (analyticAt_const (𝕜 := ℝ) (v := (0 : StripEndpoint)) (x := p))
  | @insert n S hn ih =>
    simp only [Finset.sum_insert hn]
    exact (h n (Finset.mem_insert_self _ _)).fun_add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem slopeDatum_analyticAt {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {p : P} (q K : ℕ) {v : P → ℤ → ℂ}
    (hv : ∀ n : ℤ, n.natAbs ≤ K → AnalyticAt ℝ (fun y => v y n) p) :
    AnalyticAt ℝ (fun y => slopeDatum q K (v y)) p := by
  unfold slopeDatum
  apply fin_analyticAt (f := fun n y =>
    lp.single (E := fun _ : ℤ => ℂ) 2 n (stripBracket n ^ q • v y n))
  intro n hn
  have hx : AnalyticAt ℝ (fun y => stripBracket n ^ q • v y n) p :=
    (analyticAt_const (v := stripBracket n ^ q)).smul (hv n (low_iff.mp hn))
  exact ((lp.singleContinuousLinearMap ℝ (fun _ : ℤ => ℂ) 2 n).analyticAt _).comp hx

theorem cauchySolution_finite_analyticAt {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {p : P} {T : ℝ} {s : ℕ} (hT : 0 < T) (hs : 1 ≤ s) (K : ℕ) {α : ℝ} (hα : 0 < α)
    (a : ℝ) {g z : P → StripEndpoint} {v : P → ℤ → ℂ}
    (hg : AnalyticAt ℝ g p) (hz : AnalyticAt ℝ z p)
    (hv : ∀ n : ℤ, n.natAbs ≤ K → AnalyticAt ℝ (fun y => v y n) p)
    (h : MixedAdmissible hT hs K hα a (g p)) :
    AnalyticAt ℝ (fun t =>
      cauchySolution hT hs K hα a (g t) (z t) (slopeDatum (s + 1) K (v t))) p :=
  cauchySolution_analyticAt hT hs K hα a hg hz (slopeDatum_analyticAt (s + 1) K hv) h

end StripPacked
end FPW

end
