import GMP.Panels.Schedule.JournalMax

namespace GMP.Panels.Commit.Journal

open GMP.Shell Finset

variable {n i j : ℕ} {b : Book} {o : Owners n} {order : Order n} {w : Policy}
  {x y : Fin n} {xs : List (Fin n)} {a c : Ledger}


theorem close (u : Clear b a (x::xs)) (w : Policy) (i : ℕ) :
    (terminal (record a w (b.info x.val) x.val) i).2.2 = true ↔
      (terminal a i).2.2 = true ∨ (Writes b i x ∧ closing w (b.info x.val) = true) := by
  by_cases small : (b.info x.val).kind < 3
  · simp [record,small,Writes]
  rw [record,ite_eq_right small,logExit_closed (u.head small)]
  simp [Writes,small]

theorem Clear.closed (u : Clear b a xs) (w : Policy) (i : ℕ) :
    (terminal (logs b w a xs) i).2.2 = true ↔ (terminal a i).2.2 = true ∨
      ∃ x ∈ xs, Writes b i x ∧ closing w (b.info x.val) = true := by
  induction xs generalizing a with
  | nil => simp [logs]
  | cons x xs ih =>
    rw [logs,ih (u.tail w),close u]
    simp [or_assoc]

theorem release_iff (u : Clear b a (x::xs)) :
    y ∈ released o a w (b.info x.val) ↔
      ∃ i, (terminal a i).2.2 = false ∧
        (terminal (record a w (b.info x.val) x.val) i).2.2 = true ∧ y ∈ covers o i := by
  constructor
  · intro mem
    unfold released at mem
    split at mem
    · next f =>
      refine ⟨_,(fresh_info f).2.1,?_,mem⟩
      exact (record_closed u.head).mpr (.inr ⟨rfl,f⟩)
    exact (notMem_empty _ mem).elim
  rintro ⟨i,off,on,mem⟩
  have yes := (record_closed u.head).mp on
  rw [off] at yes
  obtain ⟨rfl,f⟩ := yes.resolve_left Bool.false_ne_true
  rw [released,ite_eq_left f]
  exact mem

end GMP.Panels.Commit.Journal

