import FastLDMI.Blocking.Contract
import FastLDMI.Blocking.Balance

/-!
Nonzero matching terms of the contracted table lift to nonzero matching
terms of the original one. The lift preserves the number of crossings of
any other cut that contains the whole block or misses it.
-/

namespace FastLDMI.Blocking
open LDMI Pf Finset

variable {V K : Type} [DecidableEq V] [Field K] {A : Mat V K}
  {S T : Finset V} {r : V} {m n : V → V}

def project (S : Finset V) (r i : V) : V := if i ∈ S then r else i

structure Lifted (S T : Finset V) (r : V) (m n : V → V) (x : V) : Prop where
  inside : x ∈ S
  bump : n x = m r
  closed : ∀ y ∈ S.erase x, n y ∈ S
  outside : ∀ y ∈ T, project S r (n y) = m y

variable [Fintype V]

theorem lift_matching (a : Alt A) (d : Disjoint S T) (hr : r ∉ T)
    (h : Match (Edge (contract A S r)) (insert r T) m) :
    ∃ n x, Match (Edge A) (S ∪ T) n ∧ Lifted S T r m n x := by
  have root := mem_insert_self r T
  have ne := h.ne root
  have out := (mem_insert.mp (h.mem root)).resolve_left ne
  have e : ∑ x ∈ S, cof A S x * A x (m r) ≠ 0 := by
    have u := h.edge root
    simpa only [contract,Edge,setRow,if_pos rfl,if_neg ne,combine] using u
  obtain ⟨x,hx,hx'⟩ := exists_ne_zero_of_sum_ne_zero e
  obtain ⟨co,xy⟩ := mul_ne_zero_iff.mp hx'
  have reg : Reg A (S.erase x) := by
    rw [regular_iff a]
    rw [cof,del,if_pos hx] at co
    exact (mul_ne_zero_iff.mp co).2
  obtain ⟨p,internal⟩ := reg.matching a
  have rem : Paired m (T.erase (m r)) := by
    have eq : insert r T \ {r,m r} = T.erase (m r) := by ext; grind
    exact eq ▸ h.toPaired.remove root
  have rest : Match (Edge A) (T.erase (m r)) m := by
    refine ⟨rem,?_⟩
    intro i hi
    have im := (mem_erase.mp hi).2
    have jm := (mem_erase.mp (rem.mem hi)).2
    have a1 : i ≠ r := by rintro rfl; contradiction
    have a2 : m i ≠ r := by rintro e; rw [e] at jm; contradiction
    simpa [Edge,contract,setRow,a1,a2] using h.edge (mem_insert_of_mem im)
  have ds : Disjoint (S.erase x) (T.erase (m r)) := d.mono (erase_subset _ _) (erase_subset _ _)
  have nx : x ∉ S.erase x ∪ T.erase (m r) := by simp [disjoint_left.mp d hx]
  have ny : m r ∉ S.erase x ∪ T.erase (m r) := by simp [disjoint_right.mp d out]
  have xne : x ≠ m r := by rintro e; rw [e] at hx; exact disjoint_left.mp d hx out
  have full := (internal.join rest ds).link nx ny xne xy (a.flip xy)
  have eq : insert x (insert (m r) (S.erase x ∪ T.erase (m r))) = S ∪ T := by ext; grind
  rw [eq] at full
  refine ⟨_,x,full,hx,link_l,?_,?_⟩
  · intro i hi
    rw [link_off nx ny (mem_union_left _ hi)]
    simp only [LDMI.join,if_pos hi]
    exact (mem_erase.mp (internal.mem hi)).2
  · intro i hi
    by_cases y : i = m r
    · subst i; simp [project,hx,h.inv root]
    · have hy := mem_erase.mpr ⟨y,hi⟩
      have hz : i ∉ S.erase x := disjoint_right.mp ds hy
      have hz' := disjoint_right.mp d (mem_erase.mp (rest.mem hy)).2
      rw [link_off nx ny (mem_union_right _ hy)]
      simp [LDMI.join,hz,project,hz']

omit [Fintype V] in
theorem Lifted.count {x : V} (e : Lifted S T r m n x) (d : Disjoint S T) (hr : r ∉ T)
    (u : Paired m (insert r T)) (v : Paired n (S ∪ T))
    {C : Finset V} (side : ∀ i ∈ S, i ∈ C ↔ r ∈ C) :
    (ports ((S ∪ T) ∩ C) n).card = (ports (insert r T ∩ C) m).card := by
  have eq (z : V) : project S r z ∈ C ↔ z ∈ C := by
    by_cases h : z ∈ S
    · simpa [project,h] using (side z h).symm
    · simp [project,h]
  have inner : ∑ i ∈ S, exits C n i = exits C m r := by
    rw [sum_eq_single_of_mem x e.inside]
    · simp only [exits,e.bump,side x e.inside]
    · intro i hi hin
      have hni := e.closed i (mem_erase.mpr ⟨hin,hi⟩)
      simp [exits,side i hi,side _ hni]
  have outer : ∑ i ∈ T, exits C n i = ∑ i ∈ T, exits C m i := by
    apply sum_congr rfl
    intro i hi
    have h : m i ∈ C ↔ n i ∈ C := by rw [← e.outside i hi,eq]
    simp [exits,h]
  apply Nat.cast_injective (R := ℤ)
  rw [← exits_sum v,← exits_sum u,sum_union d,sum_insert hr,inner,outer]

end FastLDMI.Blocking
