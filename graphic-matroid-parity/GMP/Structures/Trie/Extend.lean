import GMP.Structures.Trie.Storage
import GMP.Structures.Neighbors

/-!
# Growing the two index spaces

One new node reserves two outgoing arcs and one bucket header.
Both operations change only cells at the current end of an array.
We never need an advance bound on the number of insertions.
-/

namespace GMP.Structures

open GMP.Cost

variable {F : Type} [Field F] [DecidableEq F]

theorem append_nat : Checked F (appendCell (Y := ℕ)) := .appendCell (.scalar .index)

namespace Rings

theorem at_push_old (a : Array ℕ) (j i : ℕ) (h : i < a.size) :
    atIndex (a.push j) i = atIndex a i := by
  simp [atIndex,Array.getElem?_push,h,Nat.ne_of_lt h]

theorem at_push (a : Array ℕ) (i : ℕ) : atIndex (a.push 0) i = atIndex a i := by
  by_cases h : i < a.size
  · exact at_push_old a 0 i h
  by_cases e : i = a.size
  · subst i; simp [atIndex]
  simp [atIndex,Array.getElem?_push,h,e]

def longer (s : Data) : Run Data :=
  Cost.bind (size s.1) fun n =>
  Cost.bind (frame appendCell ((s.2,n),s.1,n)) fun u =>
  let v := frame appendCell (u.2,u.1)
  (v.1,v.2)

theorem longer_checked : Checked F longer := by
  certify_cost [append_nat (F := F)]

variable {s : Data} {M B n : ℕ} {σ : Equiv.Perm ℕ}
  {R : Type} {slot key key' : R → ℕ} {xs : List R}

theorem Maps.more {a : Array ℕ} {f : ℕ → ℕ} (h : Maps a n f) (e : f n = n) :
    Maps (a.push n) (n+1) f := by
  refine ⟨by simp [h.1],?_⟩
  intro i hi
  by_cases k : i < n
  · rw [at_push_old _ _ _ (by rw [h.1]; exact k),h.2 _ k]
  replace hi : i = n := by omega
  subst i
  rw [atIndex,Array.getElem?_push,h.1,e,ite_eq_left rfl]; rfl

theorem Valid.more (v : Valid s n σ) : Valid (longer s).1 (n+1) σ := by
  change Valid (s.1.push s.1.size,s.2.push s.1.size) _ _
  rw [v.left.1]
  have e := v.outside n le_rfl
  exact ⟨v.left.more e,v.right.more ((congrArg σ.symm e).symm.trans (σ.symm_apply_apply n)),
    fun i hi => v.outside _ (by omega)⟩

theorem Stored.more (h : Stored M B slot key xs s) :
    Stored M (B+1) slot key xs (longer s).1 := by
  obtain ⟨σ,v,l⟩ := h.linked
  refine ⟨σ,by rw [← Nat.add_assoc]; exact v.more,
    fun x hx => ⟨(l.good x hx).1,Nat.lt_succ_of_lt (l.good x hx).2⟩,l.nodup,l.free,?_⟩
  intro k hk
  by_cases e : k < B
  · exact l.bucket k e
  have g : group slot key xs k = [] := by
    have empty : xs.filter (fun x => key x == k) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      have := l.good x hx
      simp [show key x ≠ k by omega]
    rw [group,empty,List.map_nil]
  rw [g]
  exact v.outside _ (by omega)

theorem Stored.rename (h : Stored M B slot key xs s)
    (e : ∀ x ∈ xs, key' x = key x) : Stored M B slot key' xs s := by
  obtain ⟨σ,v,l⟩ := h.linked
  refine ⟨σ,v,fun x hx => by rw [e x hx]; exact l.good _ hx,l.nodup,l.free,?_⟩
  intro k hk
  have h' : group slot key' xs k = group slot key xs k := by
    unfold group
    congr 1
    exact List.filter_congr fun x hx => by rw [e x hx]
  rw [h']
  exact l.bucket k hk

end Rings

namespace Trie

def longer (s : Storage) : Run Storage :=
  Cost.bind (frame appendCell (s.1,s.2,0)) fun u =>
  frame appendCell (u.1,u.2,0)

theorem longer_checked : Checked F longer := by
  certify_cost [append_nat (F := F)]

theorem at_more (s : Storage) (i : ℕ) : atAddr (longer s).1 i = atAddr s i := by
  change Rings.atIndex ((s.2.push 0).push 0) i = _
  rw [Rings.at_push,Rings.at_push]; rfl

theorem extends_more (s : Storage) : Extends s (longer s).1 :=
  ⟨le_rfl,fun i _ => at_more s i⟩

theorem Valid.more {s : Storage} {n : ℕ} (v : Valid s n) : Valid (longer s).1 (n+1) := by
  refine ⟨?_,Nat.le_succ_of_le v.space,?_,?_,?_⟩
  · change ((s.2.push 0).push 0).size = _
    rw [Array.size_push,Array.size_push,v.length]
    omega
  · intro i
    rw [at_more]
    exact v.limit i
  · intro i h
    rw [at_more] at h
    exact v.address i h
  · intro i j h e
    rw [at_more] at h
    rw [at_more,at_more] at e
    exact v.unique _ _ h e

end Trie
end GMP.Structures
