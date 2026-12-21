import Neutral
import FPW

noncomputable section
namespace TwoWallsTest
open Set

theorem matched_local : answer := by
  intro k hk d hd
  obtain ⟨D,E,s,F,u,hD,hE,hs,hc,hu,hpair,hrad,hfar⟩ :=
    FPW.real_plane_counterexamples k hk d (by simpa only [unit, pow_two] using hd)
  have hboth (H : Set Point) (h : H = D ∨ H = E) :
      admissible H ∧ solves k d H s F := by
    obtain ⟨hext,⟨n,V,hv,hV,hdis⟩,hreg,hpde,hcont,hwall⟩ := hpair H h
    constructor
    · refine ⟨hext,n,V,hv.symm,?_,hdis⟩
      intro i
      obtain ⟨ho,hconn,hb,c,hr,hc',hper⟩ := hV i
      exact ⟨hconn,ho,hb,c,hr,fun t => (hc' t).1,fun t => (hc' t).2,hper⟩
    · unfold solves
      rw [← funext hu]
      refine ⟨hcont,hwall,hreg,hpde,?_,?_⟩
      · simpa only [unit, pow_two] using hrad
      · simpa only [unit, pow_two] using hfar
  obtain ⟨admD,solD⟩ := hboth D (Or.inl rfl)
  obtain ⟨admE,solE⟩ := hboth E (Or.inr rfl)
  exact ⟨D,E,s,F,admD,admE,hD,hE,hs,hc,solD,solE⟩

theorem rejected_local : ¬ target := neg matched_local

#print axioms matched_local
#print axioms rejected_local

end TwoWallsTest
end
