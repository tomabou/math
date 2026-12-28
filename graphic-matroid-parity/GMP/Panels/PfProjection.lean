import GMP.Panels.PfContract

/-!
# Level projection and one-shell replacement
-/

namespace GMP.Panels.Pf

open GMP.Graphic GMP.Search.Physical UMP.HI UMP.HI.Config UMP.HI.Reverse UMP.Frozen Finset

variable {V : Type} [DecidableEq V] {t : State V Bit} {U W X Y : Finset V} {x y z : V}
  {base : V → Bool} {M N : Finset (V × V)} {e : V × V}

variable [Fintype V]

theorem used (nz : marked t U x y ≠ 0) : ∃ M, OnSupport t U M ∧ touch M x y := by
  obtain ⟨M,m,v⟩ := exists_ne_zero_of_sum_ne_zero nz
  exact ⟨M,mem_terms.mp m,of_not_not (fun h => v (ite_eq_right h))⟩

theorem atVertex (bi : Bipartite base t.A) (off : x ∉ Y) :
    value t (insert x Y) = ∑ y ∈ Y, bit t.A x y * co t Y y := by
  rw [expand bi (mem_insert_self x Y),erase_insert off]
  exact sum_congr rfl fun y m => by rw [co,ite_eq_left m]

theorem Once.row (a : Once t X Y) (bi : Bipartite base t.A) (l : x ∈ X) :
    (∑ y ∈ Y, marked t (X ∪ Y) x y) = co t X x * value t (insert x Y) := by
  rw [atVertex bi (disjoint_left.mp a.apart l),mul_sum]
  exact sum_congr rfl fun y m => by rw [a.term bi l m,mul_assoc]

theorem Once.replace (a : Once t X Y) (bi : Bipartite base t.A) :
    value t (X ∪ Y) = ∑ x ∈ X, co t X x * value t (insert x Y) := by
  rw [a.sum_marked]
  exact sum_congr rfl (fun _ l => a.row bi l)

theorem Once.project (a : Once t X Y) (bi : Bipartite base t.A)
    (P : V → Prop) [DecidablePred P]
    (allowed : ∀ M, OnSupport t (X ∪ Y) M → ∀ x ∈ X, ∀ y ∈ Y, touch M x y → P x) :
    value t (X ∪ Y) = ∑ x ∈ X with P x, co t X x * value t (insert x Y) := by
  rw [a.replace bi]
  symm
  apply sum_subset (filter_subset _ _)
  intro x m no
  rw [← a.row bi m]
  apply sum_eq_zero
  intro y hy
  by_contra nz
  obtain ⟨M,h,hit⟩ := used nz
  exact no (mem_filter.mpr ⟨m,allowed _ h _ m _ hy hit⟩)

theorem Once.filter (a : Once t X Y) (bi : Bipartite base t.A)
    (P : V → V → Prop) [DecidableRel P]
    (allowed : ∀ M, OnSupport t (X ∪ Y) M → ∀ x ∈ X, ∀ y ∈ Y, touch M x y → P x y) :
    value t (X ∪ Y) = ∑ x ∈ X, ∑ y ∈ Y with P x y,
      co t X x * bit t.A x y * co t Y y := by
  rw [a.contract bi]
  refine sum_congr rfl (fun x m => Eq.symm ?_)
  apply sum_subset (filter_subset _ _)
  intro y hy no
  rw [← a.term bi m hy]
  by_contra nz
  obtain ⟨M,h,hit⟩ := used nz
  exact no (mem_filter.mpr ⟨hy,allowed _ h _ m _ hy hit⟩)

end GMP.Panels.Pf
