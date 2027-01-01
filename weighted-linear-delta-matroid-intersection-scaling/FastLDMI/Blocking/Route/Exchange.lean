import FastLDMI.Blocking.Route.Dual
import FastLDMI.Blocking.Route.Cycle

/-! The exchange matrix for a rectangular basis. Its only outgoing
source-replacement edge connects a fresh source to the one being
displaced. This closes an alternating exchange path into a cycle. -/

namespace FastLDMI.Blocking.Route
open LDMI Finset Matrix Arms.Dag
open scoped symmDiff Matrix
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {S L P Q W U C : Finset I} {A : I → I → K} {x y z w ρ : I → K}
    {i j k a b s t q : I}
variable {D : I → I → K}


/-- Row `i` is the new column, paired with old dual coordinate `j`. -/
def exchange (A D : I → I → K) (S P : Finset I) (s q : I) (i j : I) : K :=
  if i ∈ P then D j i
  else if i ∈ S then if i=s ∧ j=q then 1 else 0
  else D j ⬝ᵥ A i

structure Anchor (S P : Finset I) (s q : I) : Prop where
  fresh : s ∈ S \ P
  old : q ∈ P ∩ S

theorem exchange_target (p : i ∈ P) :
    exchange A D S P s q i j = D j i := by simp [exchange,p]

theorem exchange_via (u : i ∉ P) (v : i ∉ S) :
    exchange A D S P s q i j = D j ⬝ᵥ A i := by simp [exchange,u,v]

theorem Anchor.edge (a : Anchor S P s q) (A D : I → I → K) :
    exchange A D S P s q s q ≠ 0 := by
  obtain ⟨g,b⟩ := mem_sdiff.mp a.fresh
  simp [exchange,b,g]

theorem source_out (r : i ∈ S) (n : i ∉ P)
    (v : exchange A D S P s q i j ≠ 0) : i=s ∧ j=q := by
  by_contra e
  simp [exchange,n,r,e] at v

theorem Dual.source_in (d : Dual A S P x y D) (h : Works A S P x y)
    (r : j ∈ P ∩ S) (v : exchange A D S P s q i j ≠ 0) : i=s ∧ j=q := by
  obtain ⟨p,k⟩ := mem_inter.mp r
  have z := d.source h p k
  by_contra e
  simp [exchange,e,z] at v

theorem Anchor.balance (a : Anchor S P s q) (d : Dual A S P x y D)
    (h : Works A S P x y) (v : Circuit (exchange A D S P s q) L t C) :
    ((P ∆ C) ∩ S).card = 2 := by
  have left (i) (u : i ∈ C) (k : i ∈ S) (n : i ∉ P) : i=s ∧ q ∈ C := by
    obtain ⟨j,l,e⟩ := v.out i u
    obtain ⟨b,c⟩ := source_out k n e
    exact ⟨b,c ▸ l⟩
  have right (i) (u : i ∈ C) (k : i ∈ S) (n : i ∈ P) : i=q ∧ s ∈ C := by
    obtain ⟨j,l,e⟩ := v.incoming u
    obtain ⟨b,c⟩ := d.source_in h (mem_inter.mpr ⟨n,k⟩) e
    exact ⟨c,b ▸ l⟩
  obtain ⟨hs,ns⟩ := mem_sdiff.mp a.fresh
  obtain ⟨pq,hq⟩ := mem_inter.mp a.old
  by_cases k : s ∈ C
  · have z := (left s k hs ns).2
    have eq : (P ∆ C) ∩ S = insert s ((P ∩ S).erase q) := by
      ext i
      simp only [mem_inter,mem_symmDiff,mem_insert,mem_erase]
      grind
    rw [eq,card_insert_of_notMem (by simp [ns]),card_erase_add_one a.old]
    exact h.1
  have eq : (P ∆ C) ∩ S = P ∩ S := by
    ext i
    simp only [mem_inter,mem_symmDiff]
    grind
  rw [eq,h.1]

end
end FastLDMI.Blocking.Route
