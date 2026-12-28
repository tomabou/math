import GMP.Panels.Terminal

/-!
# A checked ledger update

The returned flag causes the owner list to be read on just the
first closure, even if many positions of the same owner are used.
-/

namespace GMP.Panels.Commit

open GMP.Cost GMP.Shell

def stamp (z : Ledger × Policy × Meta × ℕ) : Run (Ledger × Bool) :=
  let m := z.2.2.1
  branch (Cost.lt m.kind 3) (fun _ => ret (z.1,false)) fun _ =>
  Cost.bind (Cost.read z.1 m.shell vacant) fun old =>
  Cost.bind (update (z.2.1,m,z.2.2.2,old)) fun t =>
  let u := edit (t.2,z.1) m.shell t.1
  ((u.1.2,u.1.1),u.2)

theorem stamp_checked : Checked Bit stamp := by certify_cost [update_expr]

variable {w : Policy} {m : Meta} {x H : ℕ} {a : Ledger}

def record (a : Ledger) (w : Policy) (m : Meta) (x : ℕ) :=
  if m.kind < 3 then a else logExit a w m x

def fresh (a : Ledger) (w : Policy) (m : Meta) : Bool :=
  if m.kind < 3 then false else emit w m (terminal a m.shell)

def stampCost (a : Ledger) (m : Meta) :=
  if m.kind < 3 then 2 else if (terminal a m.shell).1 < m.step then 24 else 20

theorem stamp_eq (a : Ledger) (w : Policy) (m : Meta) (x : ℕ) :
    stamp (a,w,m,x) = ((record a w m x,fresh a w m),stampCost a m) := by
  by_cases small : m.kind < 3
  · simp [stamp,Cost.lt,branch,ret,small,record,fresh,stampCost]
  · by_cases new : (terminal a m.shell).1 < m.step <;>
      simp only [stamp,Cost.bind,branch,Cost.lt,small,decide_false,Bool.false_eq_true,ite_false,
        Cost.read,edit,Cost.write,update_eq,record,fresh,logExit,stampCost,terminal] at * <;>
      simp [new]

theorem stampCost_le (a : Ledger) (m : Meta) : stampCost a m ≤ 24 := by
  unfold stampCost
  split_ifs <;> decide

theorem record_size (a : Ledger) (w : Policy) (m : Meta) (x : ℕ) :
    (record a w m x).size = a.size := by unfold record; split <;> simp [logExit_size]

theorem fresh_info (e : fresh a w m = true) :
    ¬ m.kind < 3 ∧ (terminal a m.shell).2.2 = false ∧ closing w m = true := by
  simpa [fresh,emit] using e

theorem record_closed (inside : ¬ m.kind < 3 → m.shell < a.size) :
    (terminal (record a w m x) H).2.2 = true ↔
      (terminal a H).2.2 = true ∨ (H = m.shell ∧ fresh a w m = true) := by
  by_cases sm : m.kind < 3
  · simp [record,sm,fresh]
  rw [record,ite_eq_right sm,logExit_closed (inside sm)]
  by_cases e : H = m.shell
  · subst H
    cases k : (terminal a m.shell).2.2 <;> simp [fresh,emit,sm,k]
  · simp [e]

theorem record_step (inside : ¬ m.kind < 3 → m.shell < a.size) :
    (terminal (record a w m x) H).1 =
      max (terminal a H).1 (if ¬ m.kind < 3 ∧ H = m.shell then m.step else 0) := by
  by_cases sm : m.kind < 3
  · simp [record,sm]
  · simp [record,sm,logExit_step (inside sm)]

end GMP.Panels.Commit
