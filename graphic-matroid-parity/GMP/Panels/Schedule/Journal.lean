import GMP.Panels.Diary

namespace GMP.Panels.Commit.Journal

open GMP.Shell Finset

variable {n i j : ℕ} {b : Book} {o : Owners n} {order : Order n} {w : Policy}
  {x y : Fin n} {xs : List (Fin n)} {a c : Ledger}


def Writes (b : Book) (i : ℕ) (x : Fin n) :=
  ¬(b.info x.val).kind < 3 ∧ i = (b.info x.val).shell

def Clear (b : Book) (a : Ledger) (xs : List (Fin n)) : Prop :=
  ∀ i, ∀ x ∈ xs, Writes b i x → i < a.size

theorem Clear.tail (u : Clear b a (x::xs)) (w : Policy) :
    Clear b (record a w (b.info x.val) x.val) xs := by
  intro i y my hit
  rw [record_size]
  exact u i y (List.mem_cons_of_mem _ my) hit

theorem Clear.head (u : Clear b a (x::xs)) :
    ¬(b.info x.val).kind < 3 → (b.info x.val).shell < a.size :=
  fun high => u _ _ List.mem_cons_self ⟨high,rfl⟩

theorem size (b : Book) (w : Policy) (a : Ledger) (xs : List (Fin n)) :
    (logs b w a xs).size = a.size := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => rw [logs,ih,record_size]

theorem keep (u : Clear b a (x::xs)) (w : Policy) (i : ℕ) :
    let c := record a w (b.info x.val) x.val
    ((terminal a i).1 = (terminal c i).1 ∧ (terminal a i).2.1 = (terminal c i).2.1) ∨
    (Writes b i x ∧ (b.info x.val).step = (terminal c i).1 ∧
      firstName x.val = (terminal c i).2.1) := by
  by_cases small : (b.info x.val).kind < 3
  · simp [record,small]
  by_cases key : i = (b.info x.val).shell
  · subst i
    simp only [record,ite_eq_right small,terminal_here (u.head small)]
    unfold replacement
    split
    · exact .inr ⟨⟨small,rfl⟩,rfl,rfl⟩
    exact .inl ⟨rfl,rfl⟩
  simp [record,small,terminal_there (Ne.symm key)]

end GMP.Panels.Commit.Journal
