import GMP.Panels.Close

/-!
# Recording the last exit of a growing maximal shell

Only the greatest selected step of each shell is retained. Shell
labels cannot be toggled step by step, since the eventual terminal
cofactor can replace the entire previous path.
-/

namespace GMP.Panels.Commit

open GMP.Cost GMP.Shell

/-- The step number, first global name of the terminal record,
and a flag recording whether the shell has been closed. -/
abbrev Terminal := ℕ × ℕ × Bool
abbrev Ledger := Array Terminal

def vacant : Terminal := (0,0,false)

/-- The flag is true for policy T. The second entry is the central depth. -/
abbrev Policy := Bool × ℕ

def closing (w : Policy) (m : Meta) : Bool := !w.1 || decide (m.level = w.2)
def firstName (x : ℕ) := x - x%2

def replacement (w : Policy) (m : Meta) (x : ℕ) (u : Terminal) : Terminal :=
  let shut := u.2.2 || closing w m
  if u.1 < m.step then (m.step,firstName x,shut) else (u.1,u.2.1,shut)

def emit (w : Policy) (m : Meta) (u : Terminal) : Bool :=
  !u.2.2 && closing w m

def update (z : Policy × Meta × ℕ × Terminal) : Run (Terminal × Bool) :=
  let w := z.1
  let m := z.2.1
  let x := z.2.2.1
  let u := z.2.2.2
  Cost.bind (Cost.neg w.1) fun short =>
  Cost.bind (Cost.eq m.level w.2) fun center =>
  Cost.bind (Cost.disj short center) fun closeNow =>
  Cost.bind (Cost.disj u.2.2 closeNow) fun shut =>
  Cost.bind (Cost.neg u.2.2) fun openNow =>
  Cost.bind (Cost.conj openNow closeNow) fun out =>
  branch (Cost.lt u.1 m.step)
    (fun _ =>
      Cost.bind (Cost.mod x 2) fun shift =>
      Cost.bind (Cost.sub x shift) fun id =>
      ret ((m.step,id,shut),out))
    (fun _ => ret ((u.1,u.2.1,shut),out))

theorem update_expr : Expr Bit update := by certify_cost

variable {w : Policy} {m : Meta} {x H : ℕ} {u : Terminal} {a : Ledger}

theorem update_eq (w : Policy) (m : Meta) (x : ℕ) (u : Terminal) :
    update (w,m,x,u) = ((replacement w m x u,emit w m u),if u.1 < m.step then 18 else 14) := by
  by_cases e : u.1 < m.step <;>
    simp [update,replacement,emit,closing,firstName,Cost.bind,Cost.neg,Cost.eq,Cost.disj,
      Cost.conj,Cost.lt,Cost.mod,Cost.sub,branch,ret,e]

def terminal (a : Ledger) (H : ℕ) := a[H]?.getD vacant

def logExit (a : Ledger) (w : Policy) (m : Meta) (x : ℕ) : Ledger :=
  a.setIfInBounds m.shell (replacement w m x (terminal a m.shell))

theorem logExit_size (a : Ledger) (w : Policy) (m : Meta) (x : ℕ) :
    (logExit a w m x).size = a.size := by simp [logExit]

theorem terminal_here (inside : m.shell < a.size) :
    terminal (logExit a w m x) m.shell = replacement w m x (terminal a m.shell) := by
  simp [logExit,terminal,Array.setIfInBounds,inside]

theorem terminal_there (diff : m.shell ≠ H) :
    terminal (logExit a w m x) H = terminal a H := by
  by_cases inside : m.shell < a.size <;>
    simp [logExit,terminal,Array.setIfInBounds,inside,diff]

theorem logExit_closed (inside : m.shell < a.size) :
    (terminal (logExit a w m x) H).2.2 = true ↔
      (terminal a H).2.2 = true ∨ (H = m.shell ∧ closing w m = true) := by
  by_cases h : H = m.shell
  · subst H
    rw [terminal_here inside]
    unfold replacement
    split <;> simp
  · simp [terminal_there (Ne.symm h),h]

theorem logExit_step (inside : m.shell < a.size) :
    (terminal (logExit a w m x) H).1 = max (terminal a H).1 (if H = m.shell then m.step else 0) := by
  by_cases h : H = m.shell
  · subst H
    rw [terminal_here inside]
    unfold replacement
    split <;> simp <;> omega
  · simp [terminal_there (Ne.symm h),h]

end GMP.Panels.Commit
