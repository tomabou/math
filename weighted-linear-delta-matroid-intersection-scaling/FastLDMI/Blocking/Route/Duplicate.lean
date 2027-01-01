import FastLDMI.Blocking.Route.Survivor

/-! A higher copy of a selected row dies. A residual row operation
at that copy subtracts the selected row, contradicting the ordered
support of a surviving operation. -/

namespace FastLDMI.Blocking.Route
open LDMI Finset Matrix Arms.Dag
open scoped symmDiff Matrix
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {S L P Q W U C : Finset I} {A : I → I → K} {x y z w ρ : I → K}
    {i j k a b s t q : I}
variable {D : I → I → K}


def Same (A : I → I → K) (x y : I → K) (i j : I) : Prop :=
  x i = x j ∧ y i = y j ∧ ∀ k, A k i = A k j

def Higher (A : I → I → K) (S L : Finset I) (x y : I → K) (i j : I) : Prop :=
  j ∈ L \ S ∧ i < j ∧ Same A x y i j

def difference (K : Type) [Field K] (i j : I) : I → K :=
  LDMI.basis i - LDMI.basis j

theorem diff_dot : difference K i j ⬝ᵥ z = z i - z j := by
  rw [difference,sub_dotProduct]
  simp [dotProduct,LDMI.basis]

omit [Fintype I] in
theorem diff_supp (a : i ∈ P) (b : j ∈ P) : Supp P (difference K i j) := by
  intro k n
  have e : k ≠ i := fun e => n (e.symm ▸ a)
  have f : k ≠ j := fun e => n (e.symm ▸ b)
  simp [difference,LDMI.basis,e,f]

theorem Works.unique_row (h : Works A S P x y) (a : i ∈ P) (b : j ∈ P)
    (e : Same A x y i j) : i=j := by
  by_contra n
  have r := h.2 _ (diff_supp a b)
    (fun k _ => by rw [diff_dot,e.2.2 k,sub_self])
    (by rw [diff_dot,e.1,sub_self]) (by rw [diff_dot,e.2.1,sub_self])
  simpa [difference,LDMI.basis,n] using r i

theorem Dual.duplicate (d : Dual A S P x y D) (h : Works A S P x y)
    (a : i ∈ P) (b : j ∉ P) (e : Same A x y i j) :
    D j = difference K j i := by
  apply h.unique
  · intro k n
    have u : k ≠ i := fun u => n (u.symm ▸ a)
    simp [d.off _ k n,difference,LDMI.basis,u,eq_comm]
  · intro k n
    have u : j ≠ k := fun u => b (u.symm ▸ (mem_sdiff.mp n).1)
    rw [d.via _ k n,if_neg u,diff_dot,e.2.2 k,sub_self]
  · rw [d.left,diff_dot,e.1,sub_self]
  rw [d.right,diff_dot,e.2.1,sub_self]

theorem Best.dead (b : Best A S L P x y) (o : Tri A) (d : Dual A S P x y D)
    (a : i ∈ P) (r : Higher A S L x y i j) : ¬ Live A D S L P j := by
  intro h
  have g := h.later b d o i a r.2.1.le
  rw [d.duplicate b.2.1 a h.unused r.2.2] at g
  simp [difference,LDMI.basis,r.2.1.ne] at g

theorem Live.vanish (h : Live A D S L P k) (b : Best A S L P x y)
    (o : Tri A) (d : Dual A S P x y D) (a : i ∈ P)
    (r : Higher A S L x y i j) : D k ⬝ᵥ A j = 0 := by
  by_contra e
  have n : j ∉ P := fun m => r.2.1.ne (b.2.1.unique_row a m r.2.2)
  obtain ⟨l,u⟩ := mem_sdiff.mp r.1
  exact b.dead o d a r (.step h l u n e)

end
end FastLDMI.Blocking.Route
