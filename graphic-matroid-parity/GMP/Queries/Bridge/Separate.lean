import GMP.Queries.Bridge.Hold

/-!
# Splitting the input by location

The pool is the only directory used for routing. An insertion
never sees a live slot. For a deletion, an occupied slot also
supplies the anchored row and both of its graph names.
-/

namespace GMP.Queries.Bridge

open GMP.Cost GMP.Structures GMP.Structures.Mutations Keys.Index
open Keys (Bit)

variable {A B S Y : Type} {d c k : ℕ} {C : Config}
  {v : Multiset (Edge A B)} {b : Multiset (Row A)} {r : Row A}
  {s : Pool.Data (Base A B)} {M : ℕ}

theorem input_cons (x : Edge A B) :
    input (x ::ₘ v) b = thin x ::ₘ input v b := by simp [input]

theorem input_add (a : Row A) :
    input v (a ::ₘ b) = a ::ₘ input v b := by simp [input]

theorem input_card : (input v b).card = v.card+b.card := by simp [input]

theorem input_source (l : Legal M (input v b)) : Legal M b :=
  l.shrink (Multiset.le_add_left _ _)

theorem separated (a : Pool.Valid M s v) (l : Legal M (r ::ₘ input v b)) (blank : Base A B) :
    (Pool.fetch blank (s,r.1)).1.1 = false := by
  obtain ⟨bound,fresh,_⟩ := Pool.split l
  apply a.absent blank bound
  intro old
  obtain ⟨x,hx,g⟩ := Multiset.mem_map.mp old
  exact fresh (Multiset.mem_map.mpr
    ⟨thin x,Multiset.mem_add.mpr (.inl (Multiset.mem_map.mpr ⟨_,hx,rfl⟩)),g⟩)

theorem separate (a : Pool.Valid M s v) (l : Legal M (input v b)) (blank : Base A B)
    {y : Multiset (Row A)} (op : input v b = r ::ₘ y) :
    (∃ v' x, v = x ::ₘ v' ∧ r = thin x ∧
      y = input v' b ∧ (Pool.fetch blank (s,r.1)).1 = (true,x.2)) ∨
    (∃ b', b = r ::ₘ b' ∧ y = input v b' ∧ (Pool.fetch blank (s,r.1)).1.1 = false) := by
  have m : r ∈ input v b := op.symm ▸ Multiset.mem_cons_self r y
  rcases Multiset.mem_add.mp m with left|right
  · obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp left
    obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem hx
    have hit := (a.fetch (l.good _ m) blank (x := x.2)).mpr hx
    rw [input_cons,Multiset.cons_inj_right] at op
    exact .inl ⟨_,x,rfl,rfl,op.symm,hit⟩
  · obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem right
    rw [input_add] at l op
    rw [Multiset.cons_inj_right] at op
    exact .inr ⟨_,rfl,op.symm,separated a l blank⟩

end GMP.Queries.Bridge
