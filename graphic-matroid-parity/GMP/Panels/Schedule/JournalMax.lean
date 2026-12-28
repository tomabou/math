import GMP.Panels.Schedule.Journal

namespace GMP.Panels.Commit.Journal

open GMP.Shell Finset

variable {n i j : ℕ} {b : Book} {o : Owners n} {order : Order n} {w : Policy}
  {x y : Fin n} {xs : List (Fin n)} {a c : Ledger}


theorem Clear.maximum (u : Clear b a xs) (w : Policy) (i : ℕ) :
    (terminal a i).1 ≤ (terminal (logs b w a xs) i).1 ∧
    ∀ x ∈ xs, Writes b i x → (b.info x.val).step ≤ (terminal (logs b w a xs) i).1 := by
  induction xs generalizing a with
  | nil => exact ⟨le_rfl,by simp⟩
  | cons x xs ih =>
    rw [logs]
    obtain ⟨prior,last⟩ := ih (u.tail w)
    rw [record_step u.head] at prior
    obtain ⟨left,right⟩ := max_le_iff.mp prior
    refine ⟨left,?_⟩
    intro y mem hit
    rcases List.mem_cons.mp mem with rfl|mem
    · unfold Writes at hit
      rw [ite_eq_left hit] at right
      exact right
    exact last y mem hit

theorem Clear.origin (u : Clear b a xs) (w : Policy) (i : ℕ) :
    let c := logs b w a xs
    ((terminal a i).1 = (terminal c i).1 ∧ (terminal a i).2.1 = (terminal c i).2.1) ∨
    ∃ x ∈ xs, Writes b i x ∧ (b.info x.val).step = (terminal c i).1 ∧
      firstName x.val = (terminal c i).2.1 := by
  induction xs generalizing a with
  | nil => exact .inl ⟨rfl,rfl⟩
  | cons x xs ih =>
    rw [logs]
    rcases ih (u.tail w) with ⟨fst,snd⟩|⟨y,mem,win⟩
    · rcases keep u w i with ⟨l,r⟩|⟨yes,m,p⟩
      · exact .inl ⟨l.trans fst,r.trans snd⟩
      exact .inr ⟨x,List.mem_cons_self,yes,m.trans fst,p.trans snd⟩
    exact .inr ⟨y,List.mem_cons_of_mem _ mem,win⟩

end GMP.Panels.Commit.Journal
