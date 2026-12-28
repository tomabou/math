import GMP.Time.Search.CutRead

/-!
# Partial output of the reverse cut sweep
-/

namespace GMP.Search.Frozen

open GMP.Graphic GMP.Cost GMP.Panels.Ancestry Cuts Names Ordered.Input UMP.HI

variable {n m k i j a : ℕ} {x : Node n m} {t : State (Node n m) Bit}
  {c : Config (Node n m)} {f : Family (Node n m)} {u : Token (Node n m)}
  {q : Book} {p : Tags.Table} {b : Memo} {d : Table}

def getRow (d : Table) (j : ℕ) := d[j]?.getD Row.blank

structure Drawn (d : Table) (f : Family (Node n m)) (c : Config (Node n m))
    (t : State (Node n m) Bit) (k i : ℕ) : Prop where
  size : d.size = 2*Tree.capacity n m
  active : ∀ j, f.keep k j → i ≤ j →
    getRow d (f.cid k j) = cutRow f c t k j
  other : ∀ r, (∀ j, f.keep k j → i ≤ j → r ≠ f.cid k j) → getRow d r = Row.blank

theorem blank_jumps (f : Family (Node n m)) (k : ℕ) :
    Written (Array.replicate (2*Tree.capacity n m) (0,0)) f k f.size := by
  refine ⟨Array.size_replicate,?_,fun _ hi a => (hi.not_ge a).elim⟩
  simp [memo,N_pos n m]

theorem blank_rows (f : Family (Node n m)) (c : Config (Node n m))
    (t : State (Node n m) Bit) (k : ℕ) :
    Drawn (Array.replicate (2*Tree.capacity n m) Row.blank) f c t k f.size := by
  refine ⟨Array.size_replicate,fun _ h a => (h.1.not_ge a).elim,?_⟩
  intro i _
  by_cases small : i < 2*Tree.capacity n m <;> simp [getRow,small]

theorem Written.advance (w : Written b f k (i+1)) (hi : i < Tree.capacity n m) :
    Written (b.setIfInBounds (Tree.capacity n m+i) (f.climb k i)) f k i := by
  have lt : Tree.capacity n m+i < b.size := by rw [w.size]; omega
  refine ⟨(Array.size_setIfInBounds ..).trans w.size,?_,?_⟩
  · have nz : Tree.capacity n m+i ≠ 0 := by omega
    rw [memo,Array.getElem?_setIfInBounds]; simp only [nz,ite_false]; exact w.zero
  intro j hj low
  rcases low.eq_or_lt with rfl|l
  · simp [memo,lt]
  simpa [memo,l.ne] using w.known _ hj l

theorem safe_write (d : Table) (j : ℕ) (v : Row) (r : ℕ) (h : j < d.size) :
    getRow (d.setIfInBounds j v) r = if r=j then v else getRow d r := by
  by_cases e : r = j
  · simp [getRow,e,h]
  simp [getRow,e,Ne.symm e]

theorem Drawn.advance (w : Drawn d f c t k (i+1)) (h : Frame f c t k p q)
    (hi : i < f.size) :
    let v := (entry f c t k i).2
    Drawn (d.setIfInBounds v.1 v.2) f c t k i := by
  have pos : 0 < d.size := by rw [w.size]; exact Nat.mul_pos (by decide) (N_pos _ _)
  have range : f.cid k i < d.size := by rw [w.size]; exact Family.cid_bound h.book.bound hi
  by_cases keep : f.keep k i
  · simp only [entry,ite_eq_left keep]
    refine ⟨(Array.size_setIfInBounds ..).trans w.size,?_,?_⟩
    · intro j hj low
      rw [safe_write _ _ _ _ range]
      rcases low.eq_or_lt with rfl|lt
      · exact ite_eq_left rfl
      rw [ite_eq_right (fun e => lt.ne (h.date.cid_inj keep hj e.symm))]
      exact w.active _ hj lt
    intro a non
    rw [safe_write _ _ _ _ range,ite_eq_right (non i keep le_rfl)]
    exact w.other _ (fun _ m h => non _ m (Nat.le_of_succ_le h))
  simp only [entry,ite_eq_right keep]
  refine ⟨(Array.size_setIfInBounds ..).trans w.size,?_,?_⟩
  · intro j hj low
    rw [safe_write _ _ _ _ pos,ite_eq_right (Family.cid_pos _ _ _).ne']
    exact w.active _ hj (lt_of_le_of_ne low (fun e => keep (e.symm ▸ hj)))
  intro a non
  rw [safe_write _ _ _ _ pos,w.other _ (fun _ m h => non _ m (Nat.le_of_succ_le h)),ite_self]

end GMP.Search.Frozen
