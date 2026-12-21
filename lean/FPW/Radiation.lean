import FPW.Contract

noncomputable section
namespace FPW
open Set

def radiativeDiff (k : ℝ) (s : Field) (r : ℝ) (e : ℂ) :=
  fderiv ℝ s ((r : ℂ) * e) e - Complex.I * (k : ℂ) * s ((r : ℂ) * e)

theorem farTrace_add (k : ℝ) (s t : Field) (r : ℝ) (e : ℂ) :
    farTrace k (s+t) r e = farTrace k s r e + farTrace k t r e := by
  simp only [farTrace, Pi.add_apply, mul_add]

theorem farTrace_smul (k : ℝ) (s : Field) (r : ℝ) (e z : ℂ) :
    farTrace k (z • s) r e = z * farTrace k s r e := by
  simp only [farTrace, Pi.smul_apply, smul_eq_mul]
  ring

variable {k : ℝ} {s t F G : Field}

theorem FarExpansion.add (hs : FarExpansion k s F) (ht : FarExpansion k t G) :
    FarExpansion k (s+t) (F+G) := by
  obtain ⟨a, b, ha, hb, hs⟩ := hs
  obtain ⟨c, d, hc, _, ht⟩ := ht
  refine ⟨a+c, max b d, by positivity, hb.trans_le (le_max_left _ _), ?_⟩
  intro r hr e he
  rw [farTrace_add, Pi.add_apply, add_sub_add_comm, add_div]
  exact (norm_add_le _ _).trans
    (add_le_add (hs r ((le_max_left _ _).trans hr) e he) (ht r ((le_max_right _ _).trans hr) e he))

theorem FarExpansion.smul (hs : FarExpansion k s F) (z : ℂ) :
    FarExpansion k (z • s) (z • F) := by
  obtain ⟨a, b, ha, hb, hs⟩ := hs
  refine ⟨‖z‖*a+1, b, by positivity, hb, ?_⟩
  intro r hr e he
  rw [farTrace_smul, Pi.smul_apply, smul_eq_mul, ← mul_sub, norm_mul]
  refine (mul_le_mul_of_nonneg_left (hs r hr e he) (norm_nonneg _)).trans ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) (hb.le.trans hr)

theorem Sommerfeld.smul (hs : Sommerfeld k s) (z : ℂ) : Sommerfeld k (z • s) := by
  intro ε hε
  have hz : 0 < ‖z‖ + 1 := by positivity
  obtain ⟨R, hR, h⟩ := hs (ε / (‖z‖+1)) (div_pos hε hz)
  refine ⟨R, hR, fun r hr e he => ?_⟩
  have hlt := (lt_div_iff₀ hz).mp (h r hr e he)
  have hd : radiativeDiff k (z • s) r e = z * radiativeDiff k s r e := by
    unfold radiativeDiff
    rw [fderiv_const_smul_field]
    simp only [smul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  change Real.sqrt r * ‖radiativeDiff k (z • s) r e‖ < ε
  rw [hd, norm_mul, mul_left_comm, mul_comm ‖z‖]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (by positivity)) hlt

theorem Sommerfeld.add (hs : Sommerfeld k s) (ht : Sommerfeld k t)
    (hsmooth : ∃ R : ℝ, ∀ x : ℂ, R ≤ ‖x‖ → DifferentiableAt ℝ s x ∧ DifferentiableAt ℝ t x) :
    Sommerfeld k (s+t) := by
  intro ε hε
  obtain ⟨a, ha, h₁⟩ := hs (ε / 2) (half_pos hε)
  obtain ⟨b, _, h₂⟩ := ht (ε / 2) (half_pos hε)
  obtain ⟨R, h₃⟩ := hsmooth
  refine ⟨max a (max b R), ha.trans_le (le_max_left _ _), fun r hr e he => ?_⟩
  obtain ⟨hr₁, hr₂, hr₃⟩ := (show a ≤ r ∧ b ≤ r ∧ R ≤ r from by simpa using hr)
  have hd := h₃ ((r:ℂ)*e) (by simpa [norm_mul,he,abs_of_pos (ha.trans_le hr₁)])
  have hder : radiativeDiff k (s+t) r e =
      radiativeDiff k s r e + radiativeDiff k t r e := by
    unfold radiativeDiff
    rw [fderiv_add hd.1 hd.2]
    simp only [add_apply, Pi.add_apply, mul_add]
    ring
  change Real.sqrt r * ‖radiativeDiff k (s+t) r e‖ < ε
  rw [hder]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.sqrt_nonneg _)) ?_
  rw [mul_add]
  exact (add_lt_add (h₁ r hr₁ e he) (h₂ r hr₂ e he)).trans_eq (add_halves ε)

structure Radiator (k : ℝ) (D : Set ℂ) (s F : Field) : Prop where
  pde : Helmholtz k s (exterior D)
  trace : ContinuousOn s Dᶜ
  rad : Sommerfeld k s
  far : FarExpansion k s F

variable {D E : Set ℂ}

theorem Radiator.smul (hs : Radiator k D s F) (z : ℂ) : Radiator k D (z • s) (z • F) :=
  ⟨hs.pde.smul z, continuousOn_const.mul hs.trace, hs.rad.smul z, hs.far.smul z⟩

theorem Radiator.add (hs : Radiator k D s F) (ht : Radiator k E t G)
    (hD : Bornology.IsBounded D) (hE : Bornology.IsBounded E) :
    Radiator k (D ∪ E) (s+t) (F+G) := by
  have ho := exterior_open (D ∪ E)
  have h₁ := hs.pde.mono (exterior_anti (Set.subset_union_left (s := D) (t := E)))
  have h₂ := ht.pde.mono (exterior_anti (Set.subset_union_right (s := D) (t := E)))
  refine ⟨h₁.add h₂ ho, (hs.trace.mono (compl_subset_compl.mpr Set.subset_union_left)).add
    (ht.trace.mono (compl_subset_compl.mpr Set.subset_union_right)), hs.rad.add ht.rad ?_, hs.far.add ht.far⟩
  obtain ⟨R, hR⟩ := ((hD.union hE).closure).subset_ball (0 : ℂ)
  refine ⟨R, fun x hx => ?_⟩
  have hx' : x ∈ exterior (D ∪ E) := by
    intro h
    exact (not_lt.mpr hx) (by simpa using hR h)
  exact ⟨(h₁.1.contDiffAt (ho.mem_nhds hx')).differentiableAt (by norm_num),
    (h₂.1.contDiffAt (ho.mem_nhds hx')).differentiableAt (by norm_num)⟩

theorem Radiator.solution (hs : Radiator k D s F) {d : ℂ} (hd : ‖d‖ = 1)
    (hw : ∀ x ∈ frontier D, total k d s x = 0) : Solution k d D s F :=
  ⟨(planeWave_helmholtz k hd _).add hs.pde (exterior_open D),
    (planeWave_helmholtz k hd _).1.continuousOn.add hs.trace, hw, hs.rad, hs.far⟩

end FPW
