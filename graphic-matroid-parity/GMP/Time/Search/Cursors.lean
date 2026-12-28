import GMP.Time.Search.Chains

/-!
# Endpoint names after dropping zero-gap ancestors

The maximal positive rows use the numerical id of their own bud.
Every other positive row retains its creation slot. The cursor
records both the first and last positive wall above a token.
-/

namespace GMP.Search.Cuts.Family

open GMP.Graphic UMP.HI Names Ordered.Input Finset

variable {n m k a i j : ℕ} {x y : Node n m} {t : State (Node n m) Bit}
  {c : Config (Node n m)} {f : Family (Node n m)} {p : Token (Node n m)}

def cid (f : Family (Node n m)) (k i : ℕ) :=
  if f.outer k i then num (f.row i).bud else Tree.capacity n m + i

def limits (f : Family (Node n m)) (k : ℕ) (s : Finset ℕ) : ℕ × ℕ :=
  if h : s.Nonempty then (f.cid k (s.min' h),f.cid k (s.max' h)) else (0,0)

def cursor (f : Family (Node n m)) (k : ℕ) (p : Token (Node n m)) :=
  f.limits k (f.chain k p)

def climb (f : Family (Node n m)) (k i : ℕ) :=
  let old := f.cursor k (.wall i)
  if f.keep k i then (f.cid k i,if old.1 = 0 then f.cid k i else old.2) else old

theorem cid_pos (f : Family (Node n m)) (k i : ℕ) : 0 < f.cid k i := by
  unfold cid
  split
  · exact Names.positive _
  exact Nat.add_pos_left (N_pos n m) _

theorem cid_bound (hf : f.size < Tree.capacity n m) (hi : i < f.size) :
    f.cid k i < 2*Tree.capacity n m := by
  unfold cid
  split
  · have := bound (f.row i).bud
    omega
  omega

theorem cursor_nonempty (h : (f.chain k p).Nonempty) :
    f.cursor k p = (f.cid k ((f.chain k p).min' h),f.cid k ((f.chain k p).max' h)) := by
  rw [cursor,limits,dite_eq_left h]

theorem cursor_blank (h : f.chain k p = ∅) : f.cursor k p = (0,0) := by
  simp [cursor,limits,h]

theorem cursor_outer : (f.cursor k (.wall i)).1 = 0 ↔ f.outer k i := by
  by_cases h : (f.chain k (.wall i)).Nonempty
  · rw [cursor_nonempty h]
    exact iff_of_false (cid_pos _ _ _).ne' (show ¬ f.outer k i from h.ne_empty)
  have e := not_nonempty_iff_eq_empty.mp h
  exact iff_of_true (congrArg Prod.fst (cursor_blank e)) e

theorem cursor_bound (hf : f.size < Tree.capacity n m) (k : ℕ) (p : Token (Node n m)) :
    (f.cursor k p).1 < 2*Tree.capacity n m := by
  by_cases h : (f.chain k p).Nonempty
  · rw [cursor_nonempty h]
    exact cid_bound hf (mem_chain.mp (min'_mem _ h)).1.1
  rw [cursor_blank (not_nonempty_iff_eq_empty.mp h)]
  exact Nat.mul_pos (by decide) (N_pos n m)

namespace Sound

variable (r : Sound f t)
include r

theorem lift_cursor (on : f.active p) (e : f.parent p = some i) :
    f.cursor k p = f.climb k i := by
  have hi := (r.below p on _ e).1
  rw [cursor,r.next_chain on e]
  by_cases h : f.keep k i
  · rw [ite_eq_left h,climb,ite_eq_left h]
    by_cases a : (f.chain k (.wall i)).Nonempty
    · have lt := r.after hi (min'_mem _ a)
      have up := r.after hi (max'_mem _ a)
      rw [cursor_nonempty a,limits,dite_eq_left (insert_nonempty _ _),min'_insert _ _ a,
        max'_insert _ _ a,min_eq_left lt.le,max_eq_right up.le]
      exact Prod.ext rfl (ite_eq_right (cid_pos _ _ _).ne').symm
    have empty := not_nonempty_iff_eq_empty.mp a
    rw [cursor_blank empty,empty]
    simp [limits]
  rw [ite_eq_right h,climb,ite_eq_right h]
  rfl

end Sound

namespace Dated

variable (r : Dated f c t k)
include r

theorem cid_inj (hi : f.keep k i) (hj : f.keep k j)
    (eq : f.cid k i = f.cid k j) : i = j := by
  have li := bound (f.row i).bud
  have lj := bound (f.row j).bud
  unfold cid at eq
  split_ifs at eq with a b b
  · have same := r.single _ (r.records _ hi.1).2.1 _ (r.records _ hj.1).2.1 (Names.injective eq)
    have tip := (Prod.mk.inj same).1
    exact r.outer_unique hi hj a b _ (r.records _ hi.1).2.2.1
      (tip.symm ▸ (r.records _ hj.1).2.2.1)
  all_goals omega

theorem outer_at (h : (f.chain k (.raw x)).Nonempty) :
    ∃ i, f.keep k i ∧ f.outer k i ∧ x ∈ (f.row i).members ∧
      (f.cursor k (.raw x)).2 = num (f.row i).bud := by
  have last := r.max_outer (show f.active (.raw x) from True.intro) h
  obtain ⟨keep,cover,_⟩ := mem_chain.mp (max'_mem _ h)
  refine ⟨_,keep,last,cover (mem_singleton_self _),?_⟩
  rw [cursor_nonempty h]
  exact ite_eq_left last

end Dated
end GMP.Search.Cuts.Family
