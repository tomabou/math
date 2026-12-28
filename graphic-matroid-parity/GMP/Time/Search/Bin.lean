import GMP.Time.Search.Swap

/-!
# Small-to-large unions with logical names

The physical representative names a member array. The logical name
is one arbitrary vertex of that class, chosen independently of which
side is larger. Vacated arrays have zero members.
-/

namespace GMP.Search.Union

open GMP.Cost GMP.Graphic

structure Valid (d : Data) (N : ℕ) : Prop where
  reps : d.reps.size = N
  names : d.names.size = N
  bags : d.bags.size = N
  bound : ∀ x < N, d.rep x < N
  canon : ∀ x < N, d.root x < N ∧ d.rep (d.root x) = d.rep x
  exactBag : ∀ i < N, ∀ x, x ∈ (d.bag i).toList ↔ x < N ∧ d.rep x = i
  unique : ∀ i < N, (d.bag i).toList.Nodup

variable {d : Data} {N i j k x y z : ℕ}

theorem Valid.same (v : Valid d N) (hx : x < N) (hy : y < N) :
    d.root x = d.root y ↔ d.rep x = d.rep y := by
  refine ⟨fun e => (v.canon x hx).2.symm.trans
    ((congrArg d.rep e).trans (v.canon y hy).2),?_⟩
  exact fun e => congrArg d.tag e

theorem Valid.count_le (v : Valid d N) (hi : i < N) : d.count i ≤ N := by
  have sub : (d.bag i).toList ⊆ List.range N := fun x h =>
    List.mem_range.mpr ((v.exactBag i hi x).mp h).1
  simpa [Data.count] using (v.unique i hi).length_le_of_subset sub

theorem Valid.nonempty (v : Valid d N) (hx : x < N) : 0 < d.volume x := by
  have mem := (v.exactBag _ (v.bound x hx) x).mpr ⟨hx,rfl⟩
  simpa [Data.volume,Data.count] using List.length_pos_of_mem mem

theorem Valid.disjoint (v : Valid d N) (hi : i < N) (hj : j < N) (ne : i ≠ j) :
    (d.bag i).toList.Disjoint (d.bag j).toList := by
  intro x a b
  exact ne (((v.exactBag i hi x).mp a).2.symm.trans ((v.exactBag j hj x).mp b).2)

/-- Semantics of moving class i into j, with k the surviving logical name. -/
def shift (d : Data) (i j k : ℕ) :=
  combined j k (loose d i j) (d.bag i) (d.bag j)

theorem loose_comm (d : Data) (ne : i ≠ j) : loose d i j = loose d j i := by
  unfold loose
  rw [Array.setIfInBounds_comm _ _ ne]

theorem shift_lengths (v : Valid d N) (i j k : ℕ) :
    (shift d i j k).reps.size = N ∧ (shift d i j k).names.size = N ∧
      (shift d i j k).bags.size = N := by
  simp only [shift,combined,loose,Data.reps,Data.names,Data.bags,
    changed_size,Array.size_setIfInBounds]
  exact ⟨v.reps,v.names,v.bags⟩

theorem shift_rep (v : Valid d N) (hi : i < N) (j k : ℕ) (hx : x < N) :
    (shift d i j k).rep x = if d.rep x = i then j else d.rep x := by
  change elt (changed j (d.bag i).toList d.reps) x = _
  rw [changed_get _ _ _ _ (v.reps.symm ▸ hx)]
  simp only [v.exactBag i hi,hx,true_and]
  rfl

theorem shift_tag (v : Valid d N) (i j k : ℕ) (hx : x < N) :
    (shift d i j k).tag x = if x = j then k else d.tag x :=
  get_write d.names _ _ _ (v.names.symm ▸ hx)

theorem shift_bag (v : Valid d N) (i j k : ℕ) (hz : z < N) :
    (shift d i j k).bag z =
      if z = j then d.bag j ++ d.bag i else if z = i then #[] else d.bag z := by
  have lt : z < d.bags.size := v.bags.symm ▸ hz
  change items (((d.bags.setIfInBounds i #[]).setIfInBounds j #[]).setIfInBounds j
    (d.bag j ++ d.bag i)) z = _
  rw [Array.setIfInBounds_setIfInBounds,items_write _ _ _ _ (by simpa),items_write _ _ _ _ lt]
  rfl

theorem shift_root (v : Valid d N) (hi : i < N) (hj : j < N) (k : ℕ) (hx : x < N) :
    (shift d i j k).root x =
      if d.rep x = i ∨ d.rep x = j then k else d.root x := by
  rw [Data.root,shift_rep v hi _ _ hx]
  split
  · next e => rw [shift_tag v _ _ _ hj,ite_eq_left rfl,ite_eq_left (.inl e)]
  · next ne => rw [shift_tag v _ _ _ (v.bound _ hx)]
               simp [ne,Data.root]

end GMP.Search.Union
