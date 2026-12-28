import GMP.Panels.CutPurge

/-!
# The event calendar for one maximal shell

The front of the segment stores a stack of ancestors still
containing the terminal. The back stores unexamined events. A
processed event frees the slot needed for a possible stack push.
-/

namespace GMP.Panels.Cuts

open Ancestry

abbrev Clock := ℕ × ℕ
abbrev Slots := Array ℕ

inductive Held (s : Slots) : ℕ → List ℕ → Prop where
  | nil (i : ℕ) : Held s i []
  | cons {i x xs} (pos : 0 < i) (look : s[i-1]? = some x) (tail : Held s (i-1) xs) :
      Held s i (x::xs)

structure Calendar (s : Slots) (lo hi : ℕ) (u : Clock) (past next : List ℕ) : Prop where
  first : u.1 = lo + past.length
  gap : u.1 ≤ u.2
  last : hi = u.2 + next.length
  valid : hi ≤ s.size
  stack : Held s u.1 past
  future : At s u.2 next

structure Outside (s t : Slots) (lo hi : ℕ) : Prop where
  size : t.size = s.size
  eq : ∀ j, (j < lo ∨ hi ≤ j) → t[j]? = s[j]?

variable {s t w : Slots} {lo hi i j x : ℕ} {u : Clock} {past next : List ℕ}

theorem Outside.refl (s : Slots) (lo hi : ℕ) : Outside s s lo hi := ⟨rfl,fun _ _ => rfl⟩

theorem Outside.trans (a : Outside s t lo hi) (b : Outside t w lo hi) : Outside s w lo hi :=
  ⟨b.size.trans a.size,fun j h => (b.eq j h).trans (a.eq j h)⟩

theorem Held.transfer (h : Held s i past) (same : ∀ j < i, t[j]? = s[j]?) : Held t i past := by
  induction h with
  | nil => exact .nil _
  | cons pos look _ ih =>
    exact .cons pos ((same _ (by omega)).trans look) (ih (fun j hj => same j (by omega)))

theorem Calendar.top (h : Calendar s lo hi u (x::past) next) :
    lo < u.1 ∧ s[u.1-1]? = some x ∧ Calendar s lo hi (u.1-1,u.2) past next := by
  have e := h.first
  rw [List.length_cons] at e
  cases h.stack with
  | cons _ head tail =>
    exact ⟨by omega,head,by dsimp only; omega,(Nat.sub_le _ _).trans h.gap,h.last,h.valid,tail,h.future⟩

theorem Calendar.peek (h : Calendar s lo hi u past (x::next)) :
    u.2 < hi ∧ s[u.2]? = some x ∧ Calendar s lo hi (u.1,u.2+1) past next := by
  have e := h.last
  rw [List.length_cons] at e
  exact ⟨by omega,h.future 0 _ rfl,h.first,h.gap.trans (Nat.le_succ _),by dsimp only; omega,
    h.valid,h.stack,h.future.tail⟩

theorem Calendar.push (h : Calendar s lo hi u past (x::next)) :
    let z := s.setIfInBounds u.1 x
    Outside s z lo hi ∧ Calendar z lo hi (u.1+1,u.2+1) (x::past) next := by
  obtain ⟨lt,_,tail⟩ := h.peek
  have bot : lo ≤ u.1 := h.first ▸ (Nat.le_add_right _ _)
  have upper := h.gap.trans_lt lt
  have valid := upper.trans_le h.valid
  let z := s.setIfInBounds u.1 x
  have same (i : ℕ) (ne : u.1 ≠ i) : z[i]? = s[i]? := by simp [z,ne]
  refine ⟨⟨Array.size_setIfInBounds,fun j hj => same j (by omega)⟩,?_,Nat.succ_le_succ h.gap,
    tail.last,h.valid.trans_eq Array.size_setIfInBounds.symm,?_,?_⟩
  · dsimp only; rw [List.length_cons,h.first,Nat.add_assoc]
  · refine .cons (Nat.succ_pos _) ?_ (h.stack.transfer (fun j hj => same j (by omega)))
    simp [Array.setIfInBounds,valid]
  · intro j y eq
    exact (same _ (show u.1 ≠ u.2+1+j by have := h.gap; omega)).trans (tail.future j y eq)

theorem Calendar.transfer (h : Calendar s lo hi u past next) (same : Outside s t i j)
    (apart : hi ≤ i ∨ j ≤ lo) : Calendar t lo hi u past next := by
  have first := h.first
  have gap := h.gap
  have last := h.last
  have fixed (x : ℕ) (a : lo ≤ x) (b : x < hi) := same.eq x (by omega)
  have stack (ys : List ℕ) (k : ℕ) (held : Held s k ys)
      (pos : k = lo+ys.length) (limit : k ≤ hi) : Held t k ys := by
    induction held with
    | nil => exact .nil _
    | cons gt look _ ih =>
      rw [List.length_cons] at pos
      exact .cons gt ((fixed _ (by omega) (by omega)).trans look) (ih (by omega) (by omega))
  refine ⟨first,gap,last,h.valid.trans_eq same.size.symm,stack _ _ h.stack first (by omega),?_⟩
  intro k y e
  have lt := (List.getElem?_eq_some_iff.mp e).choose
  exact (fixed (u.2+k) (by omega) (by omega)).trans (h.future k y e)

end GMP.Panels.Cuts
