import FastLDMI.Blocking.Substitute

/-! Forced pairs with a silent first row. Several such disjoint pairs
can be removed in any order. -/

namespace FastLDMI.Blocking
open LDMI Pf Finset

variable {U V K : Type} [Field K] [DecidableEq U] [Fintype U] [Fintype V]
    {A : Mat U K} {rows : U → V → K} {S D : Finset U} {f : U → U}
    {z : Option (V → K)} {i j y : U}

theorem Observes.exclusive (h : Observes A rows S z) (a : Alt A)
    (hi : i ∈ S) (hj : j ∈ S) (wi : rows i = 0) (wj : rows j = 0)
    (ei : ∀ k ∈ S, Edge A i k → k = y) (ej : ∀ k ∈ S, Edge A j k → k = y) :
    i = j := by
  by_contra ne
  obtain ⟨k,hk,n⟩ := h.row a hi wi
  obtain rfl := ei k hk n
  have nj : j ≠ k := by
    obtain ⟨l,hl,w⟩ := h.row a hj wj
    rw [← ej l hl w]
    exact a.ne w
  have u := (observes_leaf a hi hk n wi ei).mp h
  obtain ⟨l,hl,w⟩ := u.row a (show j ∈ S \ {i,k} from by grind) wj
  have := ej l (sdiff_subset hl) w
  grind

structure Pendant (A : Mat U K) (rows : U → V → K) (S D : Finset U) (f : U → U) : Prop where
  left : D ⊆ S
  right : ∀ ⦃x⦄, x ∈ D → f x ∈ S
  out : ∀ ⦃x⦄, x ∈ D → f x ∉ D
  one : ∀ ⦃x y⦄, x ∈ D → y ∈ D → f x = f y → x = y
  edge : ∀ ⦃x⦄, x ∈ D → Edge A x (f x)
  silent : ∀ ⦃x⦄, x ∈ D → rows x = 0
  leaf : ∀ ⦃x⦄, x ∈ D → ∀ y ∈ S, Edge A x y → y = f x

omit [Fintype U] [Fintype V] in
theorem Pendant.remove (u : Pendant A rows S D f) (hi : i ∈ D) :
    Pendant A rows (S \ {i,f i}) (D.erase i) f where
  left j h := by
    obtain ⟨e,hj⟩ := mem_erase.mp h
    have := u.out hi
    have := u.left hj
    grind
  right j h := by
    obtain ⟨e,hj⟩ := mem_erase.mp h
    have := u.out hj
    have := u.right hj
    have ne : f j ≠ f i := fun z => e (u.one hj hi z)
    grind
  out _ h q := u.out (mem_erase.mp h).2 (mem_erase.mp q).2
  one _ _ h k := u.one (mem_erase.mp h).2 (mem_erase.mp k).2
  edge _ h := u.edge (mem_erase.mp h).2
  silent _ h := u.silent (mem_erase.mp h).2
  leaf _ h _ k := u.leaf (mem_erase.mp h).2 _ (sdiff_subset k)

theorem Pendant.erase (u : Pendant A rows S D f) (a : Alt A) :
    Observes A rows S z ↔ Observes A rows (S \ (D ∪ D.image f)) z := by
  induction D using Finset.induction_on generalizing S with
  | empty => simp
  | @insert i D hi ih =>
    have k := mem_insert_self i D
    have v := u.remove k
    rw [erase_insert hi] at v
    rw [observes_leaf a (u.left k) (u.right k) (u.edge k) (u.silent k) (u.leaf k),ih v,
      image_insert]
    rw [show ((S \ {i,f i}) \ (D ∪ D.image f)) =
      (S \ (insert i D ∪ insert (f i) (D.image f))) by ext; grind]

end FastLDMI.Blocking
