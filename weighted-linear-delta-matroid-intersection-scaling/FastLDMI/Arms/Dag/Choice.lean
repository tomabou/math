import FastLDMI.Arms.Dag.Separate

/-! # Descending lexicographic comparison of selected positions -/
open Finset
namespace FastLDMI.Arms.Dag

variable {I : Type} [LinearOrder I] {s t u v : Finset I} {i j : I}

def Beats (s t : Finset I) := ∀ i ∈ t, i ∉ s → ∃ j ∈ s, j ∉ t ∧ i < j

theorem Beats.sub (a : t ⊆ s) : Beats s t :=
  fun _ m n => (n (a m)).elim

theorem Beats.refl (s : Finset I) : Beats s s := sub Subset.rfl

theorem Beats.eq (b : Beats s t) (m : s ⊆ t) : s = t := by
  apply Subset.antisymm m
  intro i n
  by_contra z
  obtain ⟨j,e,g,_⟩ := b _ n z
  exact g (m e)

theorem Beats.union (a : Beats s t) (b : Beats u v) (l : Disjoint s v)
    (r : Disjoint u t) : Beats (s ∪ u) (t ∪ v) := by
  intro i m n
  rw [mem_union,not_or] at n
  rcases mem_union.mp m with h|h
  · obtain ⟨j,z,w,d⟩ := a _ h n.1
    exact ⟨j,mem_union_left _ z,fun y => (mem_union.mp y).elim w (disjoint_left.mp l z),d⟩
  obtain ⟨j,z,w,d⟩ := b _ h n.2
  exact ⟨j,mem_union_right _ z,fun y => (mem_union.mp y).elim (disjoint_left.mp r z) w,d⟩

theorem Beats.add (a : Beats s t) (k : i ∉ s) :
    Beats (insert i s) (insert i t) := by
  intro j m n
  have l : j ≠ i := fun e => n (mem_insert.mpr (.inl e))
  obtain ⟨v,z,w,d⟩ := a j ((mem_insert.mp m).resolve_left l) (fun o => n (mem_insert_of_mem o))
  have b : v ≠ i := fun e => k (e ▸ z)
  exact ⟨v,mem_insert_of_mem z,fun y => (mem_insert.mp y).elim b w,d⟩

theorem Beats.latest (k : Top t i) : Beats (insert i s) t :=
  fun _ m _ => ⟨_,mem_insert_self _ _,k.out,k _ m⟩

end FastLDMI.Arms.Dag
