import GMP.Common.Column

/-!
# The third-point property for the sum of two virtual columns
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open Sum
open scoped Classical Matrix

variable {C E : SignalSpace n m}
  {V : Node n m → SignalSpace n m} {J K : h.Peak} {p : h.Loose} {g : h.Group}

open GMP.Trail GMP.Search.Names
variable {L : Library} {a₁ b₁ : Node n m} {r w : Row n m} {d : ℕ}

variable {S : Finset ℕ} {R : ℕ → Node n m}

def ThirdPoint (_h : FrozenChart G s t k a) (S : Finset ℕ) (C : SignalSpace n m) :=
  ∃ u v z, Original G s u ∧ Original G s v ∧ Original G s z ∧
    (z = 0 ∨ z ∈ S) ∧ C = unitOf u + unitOf v + unitOf z

namespace Bag

variable {h} (B : h.Bag) {ε : Bool}

theorem single_column (lab : B.Labelled R d r C) (S : Finset ℕ) : h.ThirdPoint S C := by
  obtain ⟨u,v,l,m,eq,_⟩ := lab
  exact ⟨u,v,0,l,m,.inl rfl,.inl rfl,by rw [eq]; funext y; simp⟩

theorem dictionary_item (pair : B.Mated r w)
    (ordinary : ¬ B.forced r w) (sub : ∀ i ∈ B.demand d, num (R i) ∈ S)
    (v : ℕ) (fact : v ≠ 0 → ∃ J, h.High J d r ∧
      (B.height J < d ∨ ∃ i ∈ B.demand d, v = num (R i))) :
    v = 0 ∨ v ∈ S := by
  by_cases z : v = 0
  · exact .inl z
  obtain ⟨J,high,gap|⟨i,mem,eq⟩⟩ := fact z
  · exact (ordinary ⟨J,d,gap,high,(pair J d gap).1 high⟩).elim
  exact .inr (eq.symm ▸ sub i mem)


theorem joint_column (reach : (B.view ε).virtual.Reach r w)
    (regular : ¬ B.forced r w) (reverse : ¬ B.forced w r)
    (sub : ∀ i ∈ B.demand d, num (R i) ∈ S)
    (l : B.Labelled R d r C) (m : B.Labelled R d w E) :
    h.ThirdPoint S (C+E) := by
  obtain ⟨u,v,a,b,eq,p⟩ := l
  obtain ⟨s,t,c,e,val,q⟩ := m
  have paired := B.mated reach
  have opp : B.Mated w r := fun J i gap => (paired J i gap).symm
  by_cases z : v = 0
  · subst v
    refine ⟨u,s,t,a,c,e,B.dictionary_item opp reverse sub t q,?_⟩
    rw [eq,val,show (unitOf 0 : SignalSpace n m) = 0 from funext unitOf_zero,add_zero,add_assoc]
  have y : t = 0 := by
    by_contra nz
    obtain ⟨J,hi,_⟩ := p z
    obtain ⟨K,hj,_⟩ := q nz
    exact B.one_high reach J K d hi hj
  subst t
  refine ⟨u,s,v,a,c,b,B.dictionary_item paired regular sub v p,?_⟩
  rw [eq,val,show (unitOf 0 : SignalSpace n m) = 0 from funext unitOf_zero,add_zero,add_right_comm]

end Bag
end GMP.Panels.FrozenChart
