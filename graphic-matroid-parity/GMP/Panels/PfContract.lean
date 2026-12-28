import GMP.Panels.PfCross

/-!
# Contraction at a single crossing

The proof works in the presence of cancellation. Each perfect
matching is charged to its unique marked edge. Removing that edge
leaves two independent cofactor sums.
-/

namespace GMP.Panels.Pf

open GMP.Graphic GMP.Search.Physical UMP.HI UMP.HI.Config UMP.HI.Reverse UMP.Frozen Finset

variable {V : Type} [DecidableEq V] {t : State V Bit} {U W X Y : Finset V} {x y z : V}
  {base : V → Bool} {M N : Finset (V × V)} {e : V × V}

structure Once (t : State V Bit) (X Y : Finset V) : Prop where
  apart : Disjoint X Y
  single : ∀ M, OnSupport t (X ∪ Y) M → boundary X M = 1

namespace Once

theorem inside (a : Once t X Y) (l : x ∈ X) (r : y ∈ Y) (adj : Adj t.A x y)
    (h : OnSupport t (X.erase x ∪ Y.erase y) M) (m : e ∈ M) :
    e.1 ∈ X.erase x ↔ e.2 ∈ X.erase x := by
  have off := disjoint_left.mp a.apart l
  have away := disjoint_right.mp a.apart r
  have ne : x ≠ y := fun eq => off (eq.symm ▸ r)
  have sub : X.erase x ∪ Y.erase y = ((X ∪ Y).erase x).erase y := by
    simp [erase_union_distrib,off,away,erase_eq_of_notMem]
  have miss (z : V) (mem : z ∈ X.erase x ∪ Y.erase y) : z ≠ x ∧ z ≠ y := by
    rw [sub] at mem
    exact ⟨(mem_erase.mp (mem_of_mem_erase mem)).1,(mem_erase.mp mem).1⟩
  have left := miss _ (h.2 _ m).2.1
  have right := miss _ (h.2 _ m).2.2
  rw [mem_erase,mem_erase,and_iff_right left.1,and_iff_right right.1]
  have e1 : e ≠ (x,y) := fun eq => left.1 (congrArg Prod.fst eq)
  have e2 : e ≠ (y,x) := fun eq => left.2 (congrArg Prod.fst eq)
  rw [sub] at h
  have mx := mem_union_left Y l
  have my := mem_union_right X r
  rcases adj with p|p
  · have full := add (e := (x,y)) h p ne mx my
    exact reduced a.apart l r (.inl (mem_insert_self _ _)) (a.single _ full)
      (mem_insert_of_mem m) e1 e2
  · rw [erase_right_comm] at h
    have full := add (e := (y,x)) h p ne.symm my mx
    exact reduced a.apart l r (.inr (mem_insert_self _ _)) (a.single _ full)
      (mem_insert_of_mem m) e1 e2

variable [Fintype V]

theorem sum_marked (a : Once t X Y) :
    value t (X ∪ Y) = ∑ x ∈ X, ∑ y ∈ Y, marked t (X ∪ Y) x y := by
  rw [Pf.sum,← sum_product']
  unfold marked
  rw [sum_comm]
  apply sum_congr rfl
  intro M m
  rw [sum_boole]
  change (1 : Bit) = ((joins M X Y).card : Bit)
  rw [Pf.single (mem_terms.mp m) a.apart (a.single _ (mem_terms.mp m)),Nat.cast_one]

theorem term (a : Once t X Y) (bi : Bipartite base t.A) (l : x ∈ X) (r : y ∈ Y) :
    marked t (X ∪ Y) x y = co t X x * bit t.A x y * co t Y y := by
  rw [mark bi (mem_union_left _ l) (mem_union_right _ r)]
  by_cases adj : Adj t.A x y
  · have off := disjoint_left.mp a.apart l
    have away := disjoint_right.mp a.apart r
    have sub : ((X ∪ Y).erase x).erase y = X.erase x ∪ Y.erase y := by
      simp [erase_union_distrib,off,away,erase_eq_of_notMem]
    have d := a.apart.mono (erase_subset x X) (erase_subset y Y)
    rw [sub,factor d (fun _ h _ => a.inside l r adj h),co,co,ite_eq_left l,ite_eq_left r]
    ac_rfl
  · simp [GMP.Search.Physical.zero adj]

theorem contract (a : Once t X Y) (bi : Bipartite base t.A) :
    value t (X ∪ Y) = ∑ x ∈ X, ∑ y ∈ Y, co t X x * bit t.A x y * co t Y y := by
  rw [a.sum_marked]
  exact sum_congr rfl (fun _ l => sum_congr rfl (fun _ r => a.term bi l r))

end Once
end GMP.Panels.Pf
