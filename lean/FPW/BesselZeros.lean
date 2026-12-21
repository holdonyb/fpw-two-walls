import FPW.BesselJ
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Positive zeros of J₁

The energy excludes common positive zeros of J₀ and J₁.  On intervals where
J₁ does not vanish, the angle arctan(J₀ / J₁) has derivative at most -1/2
past radius one.  Its range has length π.  This gives an unbounded sequence
of simple zeros and permits selection of the first two without numerical data.
-/

noncomputable section

namespace FPW

open Filter Topology Set
open scoped Real

def besselEnergy (x : ℝ) : ℝ := x ^ 2 * (besselJ0 x ^ 2 + besselJ1 x ^ 2)

theorem hasDerivAt_besselEnergy {x : ℝ} (hx : 0 < x) :
    HasDerivAt besselEnergy (2 * x * besselJ0 x ^ 2) x := by
  refine (((hasDerivAt_id' x).pow 2).mul
    (((hasDerivAt_besselJ0 x).pow 2).add ((hasDerivAt_besselJ1 hx.ne').pow 2))).congr_deriv ?_
  norm_num
  field_simp
  ring

theorem besselEnergy_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    besselEnergy a ≤ besselEnergy b := by
  rcases hab.eq_or_lt with rfl | h
  · exact le_rfl
  have hc : Continuous besselEnergy :=
    (continuous_id.pow 2).mul ((continuous_besselJ0.pow 2).add (continuous_besselJ1.pow 2))
  obtain ⟨c, hc', hder⟩ := exists_hasDerivAt_eq_slope besselEnergy
    (fun x => 2 * x * besselJ0 x ^ 2) h hc.continuousOn
    (fun x hx => hasDerivAt_besselEnergy (ha.trans hx.1))
  have hcp := ha.trans hc'.1
  have hdiv : 0 ≤ (besselEnergy b - besselEnergy a) / (b - a) := hder ▸
    (show 0 ≤ 2 * c * besselJ0 c ^ 2 by positivity)
  have hnonneg := (le_div_iff₀ (sub_pos.mpr h)).mp hdiv
  linarith only [hnonneg]

theorem besselEnergy_pos {x : ℝ} (hx : 0 < x) : 0 < besselEnergy x := by
  let a := min x (1 / 2)
  have ha : 0 < a := lt_min hx (by norm_num)
  have ha' : a ≤ 1 / 2 := min_le_right _ _
  have h₀ : 0 < besselJ0 a := by
    nlinarith only [(abs_le.mp (abs_besselJ0_sub_one_le a)).1, ha, ha']
  apply lt_of_lt_of_le _ (besselEnergy_mono ha (min_le_left _ _))
  unfold besselEnergy
  positivity

theorem besselJ0_ne_of_besselJ1_zero {x : ℝ} (hx : 0 < x) (hz : besselJ1 x = 0) :
    besselJ0 x ≠ 0 := by
  intro h
  have he := besselEnergy_pos hx
  simp [besselEnergy, hz, h] at he

theorem besselJ1_simple {x : ℝ} (hx : 0 < x) (hz : besselJ1 x = 0) :
    deriv besselJ1 x ≠ 0 := by
  rw [deriv_besselJ1 hx.ne', hz, zero_div, sub_zero]
  exact besselJ0_ne_of_besselJ1_zero hx hz

private def besselAngle (x : ℝ) := Real.arctan (besselJ0 x / besselJ1 x)

private theorem besselAngle_deriv_le {x : ℝ} (hx : 1 ≤ x) (hz : besselJ1 x ≠ 0) :
    deriv besselAngle x ≤ -(1 / 2) ∧ DifferentiableAt ℝ besselAngle x := by
  let q := besselJ0 x / besselJ1 x
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have hd : HasDerivAt (fun y => besselJ0 y / besselJ1 y)
      (-1 - q ^ 2 + q / x) x := by
    refine ((hasDerivAt_besselJ0 x).div (hasDerivAt_besselJ1 hx'.ne') hz).congr_deriv ?_
    unfold q
    field_simp
    ring
  have ht : HasDerivAt besselAngle (1 / (1 + q ^ 2) * (-1 - q ^ 2 + q / x)) x := hd.arctan
  refine ⟨?_, ht.differentiableAt⟩
  rw [ht.deriv]
  have hinv : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx
  have hi : 0 < x⁻¹ := inv_pos.mpr hx'
  have hq : -1 - q ^ 2 + q / x ≤ -(1 + q ^ 2) / 2 := by
    rw [div_eq_mul_inv q x]
    nlinarith only [sq_nonneg (q - x⁻¹), hinv, hi]
  calc
    _ ≤ 1 / (1 + q ^ 2) * (-(1 + q ^ 2) / 2) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    _ = _ := by field_simp

theorem besselJ1_zero_interval {a : ℝ} (ha : 1 ≤ a) :
    ∃ x ∈ Icc a (a + 2 * π), besselJ1 x = 0 := by
  by_contra h
  have hn : ∀ x ∈ Icc a (a + 2 * π), besselJ1 x ≠ 0 :=
    fun x hx hz => h ⟨x, hx, hz⟩
  have hd : ∀ x ∈ Icc a (a + 2 * π), DifferentiableAt ℝ besselAngle x :=
    fun x hx => (besselAngle_deriv_le (ha.trans hx.1) (hn x hx)).2
  have hab : a < a + 2 * π := lt_add_of_pos_right _ (by positivity)
  obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope besselAngle hab
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (Ioo_subset_Icc_self hx)).differentiableWithinAt)
  have hb := (besselAngle_deriv_le (ha.trans hc.1.le) (hn c (Ioo_subset_Icc_self hc))).1
  rw [he] at hb
  have hs := (div_le_iff₀ (sub_pos.mpr hab)).mp hb
  have hup : besselAngle a < π / 2 := Real.arctan_lt_pi_div_two _
  have hlo : -(π / 2) < besselAngle (a + 2 * π) := Real.neg_pi_div_two_lt_arctan _
  linarith only [hs, hup, hlo]

theorem exists_besselJ1_zero_gt (a : ℝ) : ∃ x : ℝ, a < x ∧ besselJ1 x = 0 := by
  obtain ⟨x, hx, hz⟩ := besselJ1_zero_interval (le_max_left 1 (a + 1))
  exact ⟨x, (lt_add_one a).trans_le ((le_max_right 1 (a + 1)).trans hx.1), hz⟩

/-- The next strictly larger zero of J₁, given a preceding nonnegative zero. -/
def besselJ1Next (a : ℝ) := sInf {x : ℝ | a < x ∧ besselJ1 x = 0}

theorem besselJ1Next_spec {a : ℝ} (ha : 0 ≤ a) (hz : besselJ1 a = 0) :
    a < besselJ1Next a ∧ besselJ1 (besselJ1Next a) = 0 ∧
      ∀ x ∈ Ioo a (besselJ1Next a), besselJ1 x ≠ 0 := by
  have hder : deriv besselJ1 a ≠ 0 := by
    rcases ha.eq_or_lt with rfl | ha'
    · rw [deriv_besselJ1_zero]
      norm_num
    · exact besselJ1_simple ha' hz
  have hp : ∀ᶠ x in 𝓝[≠] a, besselJ1 x ≠ 0 :=
    (hasDerivAt_besselJ1_integral a).differentiableAt.hasDerivAt.eventually_ne hder
  have hr : {x | besselJ1 x ≠ 0} ∈ 𝓝[>] a := by
    exact hp.filter_mono (nhdsWithin_mono a (show Ioi a ⊆ {a}ᶜ from
      fun _ hx => (show a < _ from hx).ne'))
  obtain ⟨b, hab, hfree⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hr
  let Z := {x : ℝ | a < x ∧ besselJ1 x = 0}
  have hclosed : IsClosed Z := by
    have hset : Z = Ici b ∩ {x | besselJ1 x = 0} := by
      ext x
      constructor
      · rintro ⟨hx, hxz⟩
        exact ⟨le_of_not_gt fun hxb => hfree ⟨hx, hxb⟩ hxz, hxz⟩
      · rintro ⟨hxb, hxz⟩
        exact ⟨hab.trans_le hxb, hxz⟩
    rw [hset]
    exact isClosed_Ici.inter (isClosed_eq continuous_besselJ1 continuous_const)
  have hb : BddBelow Z := ⟨a, fun _ hx => hx.1.le⟩
  have hn : Z.Nonempty := exists_besselJ1_zero_gt a
  have hm : besselJ1Next a ∈ Z := hclosed.csInf_mem hn hb
  exact ⟨hm.1, hm.2, fun _ hx hzero => hx.2.not_ge (csInf_le hb ⟨hx.1, hzero⟩)⟩

def besselJ1First := besselJ1Next 0
def besselJ1Second := besselJ1Next besselJ1First

theorem besselJ1_first_two :
    0 < besselJ1First ∧ besselJ1First < besselJ1Second ∧
    besselJ1 besselJ1First = 0 ∧ besselJ1 besselJ1Second = 0 ∧
    deriv besselJ1 besselJ1First ≠ 0 ∧ deriv besselJ1 besselJ1Second ≠ 0 ∧
    (∀ x ∈ Ioo 0 besselJ1First, besselJ1 x ≠ 0) ∧
    (∀ x ∈ Ioo besselJ1First besselJ1Second, besselJ1 x ≠ 0) := by
  obtain ⟨ha, hza, h₁⟩ := besselJ1Next_spec le_rfl besselJ1_zero
  obtain ⟨hb, hzb, h₂⟩ := besselJ1Next_spec ha.le hza
  exact ⟨ha, hb, hza, hzb, besselJ1_simple ha hza, besselJ1_simple (ha.trans hb) hzb, h₁, h₂⟩

end FPW
