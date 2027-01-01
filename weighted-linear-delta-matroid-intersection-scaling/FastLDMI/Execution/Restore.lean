import FastLDMI.Execution.Sheet
import FastLDMI.Blocking.Pipe.Tree.Recover

/-! # Recovering a winning trial

Both the saved path and the returned idle groups now keep the stack
order throughout. `divide` reads the path head first. -/

namespace FastLDMI.Blocking.Tree.Front
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Arms Arms.Dag Finset Control Numeric Numeric.Power
open MM (Result)
open MM.Schur (Sq)
noncomputable section

variable {K : Type} {N k b t m quota acc : ℕ} {X : Group N K}
  {ll rr : List (Group N K)} {axis : Axis (Fin N)} {g : Fin N → Fin N}
  {B : Sq K N} {S P : Finset (Fin N)} {u v i j : Fin N}
  {s : Stack N K} {f : Forecast N K}

variable [Field K] [DecidableEq K] {r : Extract N K}

def receipt (r : Extract N K) : Extract N K := ⟨r.mask,r.idle.reverse,r.jobs⟩

@[simp] theorem receipt_receipt (r : Extract N K) : receipt (receipt r) = r := by simp [receipt]

def recoverTime (top : List (Group N K)) (P : Finset (Fin N))
    (u v i j : Fin N) (xs : List (Fin N)) (t : ℕ) :=
  callWith 2+(divide P top).cost+fields 2+callWith 1+t+
  callWith 5+(maskCost₀ xs u v i j).cost+produce 3

inductive Restore (top : List (Group N K)) (P : Finset (Fin N))
    (u v i j : Fin N) : Extract N K → ℕ → Prop
  | run {w r xs t} : (divide P top).value = (w,r) →
      GatherArms r xs t →
      Restore top P u v i j ⟨(maskCost₀ xs u v i j).value,w,r⟩
        (recoverTime top P u v i j xs t)

theorem restore_from (p : Recover ll P u v i j r t) : Restore ll.reverse P u v i j (receipt r) t := by
  cases p with
  | run e h => exact .run e h

theorem restore_to (p : Restore ll P u v i j r t) : Recover ll.reverse P u v i j (receipt r) t := by
  cases p with
  | @run w r xs t e h =>
    have y : recoverTime ll P u v i j xs t = recoverCost ll.reverse P u v i j xs t := by
      simp [recoverTime,recoverCost]
    rw [y]
    exact .run (w:=w.reverse) (by simpa only [List.reverse_reverse] using e) h

theorem restore_exact :
    Recover ll P u v i j r t ↔ Restore ll.reverse P u v i j (receipt r) t :=
  ⟨restore_from,fun w => by simpa only [List.reverse_reverse,receipt_receipt] using restore_to w⟩

theorem restore_trial (q : Authority N K) :
    Recover q.tag.path P q.tag.left q.tag.right i j r t ↔
    Restore (ticket q).tag.path P (ticket q).tag.left (ticket q).tag.right i j (receipt r) t :=
  restore_exact

end
end FastLDMI.Blocking.Tree.Front
