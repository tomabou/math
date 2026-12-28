import GMP.Time.Search.CanopyFork

/-!
# Persistence of old rows and numbering of the new children
-/

namespace GMP.Search.Canopy

open GMP.Cost GMP.Queries.Digit

namespace Tree

variable {p : Tree} {v : Plan} {i j k : ℕ}

theorem append_old (p : Tree) (c : Keys) (n : ℕ) (h : i < p.count) :
    (p.append c n).data i = p.data i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [append,keep,ih]
    rw [append_count]; omega

theorem append_new (p : Tree) (c : Keys) (n : ℕ) (h : j < n) :
    (p.append c n).data (p.count+j) = nextRow c j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [append]
    by_cases q : j = n
    · subst j; rw [← append_count,added]
    rw [keep,ih (by omega)]
    rw [append_count]; omega

theorem same (h : j < p.count) :
    (p.split i v).data j = (p.close i).data j := (p.close i).append_old _ _ h

theorem inherited (h : j < p.count) (n : i ≠ j) :
    (p.split i v).data j = p.data j := (same h).trans (close_other _ n)

theorem split_self (a : i < p.count) :
    (p.split i v).data i = withBase (p.data i) p.count := (same a).trans (close_self _ _)

theorem entered (p : Tree) (i : ℕ) (v : Plan) (h : j < 5) :
    (p.split i v).data (p.count+j) =
      (part v.1 j,(p.depth i+1,i),(v.2.1,address v j),0) :=
  (p.close i).append_new _ _ h

theorem shape_old (h : j < p.count) : (p.split i v).shape j = p.shape j := by
  by_cases e : i = j
  · subst j; rw [shape,split_self h]; rfl
  rw [shape,inherited h e]; rfl

theorem depth_old (h : j < p.count) : (p.split i v).depth j = p.depth j := by
  by_cases e : i = j
  · subst j; rw [depth,split_self h]; rfl
  rw [depth,inherited h e]; rfl

theorem parent_old (h : j < p.count) : (p.split i v).parent j = p.parent j := by
  rw [parent,same h]
  exact close_parent p i j

theorem base_split (a : i < p.count) : (p.split i v).base i = p.count := by
  rw [base,split_self a]; rfl

theorem new_range (h : j < 5) (a : i < p.count) : (p.split i v).node (p.count+j) := by
  unfold node; rw [split_count]; omega

theorem old_range (a : p.node j) : (p.split i v).node j :=
  ⟨a.1,by rw [split_count]; exact a.2.trans_le (Nat.le_add_right ..)⟩

theorem cases_node (h : (p.split i v).node j) :
    p.node j ∨ ∃ a < 5, j = p.count+a := by
  rw [node,split_count] at h
  by_cases u : j < p.count
  · exact .inl ⟨h.1,u⟩
  exact .inr ⟨j-p.count,by omega,by omega⟩

end Tree

end GMP.Search.Canopy

