import GMP.Panels.Attempt
import GMP.Panels.Ladder

/-!
# Iterative scalar descent

The bound in the loop comes from the visible array length, not from
a scan of all current colors. The proof below the program uses the
actual mass drop on a failed comparison. The stack is allocated
once per batch and reused across calls.
-/

namespace GMP.Panels.Stack

open GMP.Cost Colors Dispatch

abbrev Control := (ℕ × ℕ × ℕ) × Bool
abbrev Cursor (S : Type) := (Control × Desk S) × Buffer
abbrev Ready (S : Type) := (Control × Buffer) × Verdict S
abbrev Work (S : Type) := Desk S × Buffer

variable {S : Type} (D : Service S)

def cursor (h f d : ℕ) (flag : Bool) (s : Desk S) (a : Buffer) : Cursor S :=
  ((((h,f,d),flag),s),a)

def proceed (p : Ready S) : Run (Cursor S × Bool) :=
  let h := p.1.1.1.1
  let f := p.1.1.1.2.1
  let d := p.1.1.1.2.2
  let s := p.2.1
  let a := p.1.2
  branch (ret p.2.2.1) (fun _ =>
    Cost.bind (sub d 1) fun next =>
    let z := edit (cursor h f next false s a) next p.2.2.2
    ((z.1,false),z.2)) fun _ =>
  branch (Cost.eq d h) (fun _ => ret (cursor h f d false s a,true)) fun _ =>
  Cost.bind (add d 1) fun next =>
  ret (cursor h f next false s a,false)

def tick (p : Cursor S) : Run (Cursor S × Bool) :=
  let h := p.1.1.1.1
  let f := p.1.1.1.2.1
  let d := p.1.1.1.2.2
  branch (Cost.eq d 0)
    (fun _ => ret (cursor h f d true p.1.2 p.2,true)) fun _ =>
  Cost.bind (read p.2 d (0,0)) fun ij =>
  Cost.bind (frame (Dispatch.attempt D) ((p.1.1,p.2),p.1.2,d,ij)) proceed

def descend (p : Cursor S) : Run (Work S × Bool) :=
  let z := repeatUntil p.1.1.1.2.1 (fun _ => tick D) p
  (((z.1.1.2,z.1.2),z.1.1.1.2),z.2)

/-- The top key is (height, first global row id, second global row id). -/
def ask (p : Work S × Keys) : Run (Work S × Bool) :=
  let h := p.2.1
  branch (test (p.1.1.2,p.2.2)) (fun _ =>
    Cost.bind (size p.1.1.2.1) fun n =>
    Cost.bind (mul 4 n) fun load =>
    Cost.bind (add load h) fun base =>
    Cost.bind (add base 1) fun bound =>
    Cost.bind (edit (cursor h bound h false p.1.1 p.1.2) h p.2.2) (descend D))
    (fun _ => ret (p.1,false))

theorem proceed_checked : Checked Bit (proceed (S := S)) := by
  unfold proceed cursor
  certify_cost

theorem tick_checked : Checked Bit (tick D) := by
  unfold tick cursor
  certify_cost [Checked.frame (W := Control × Buffer) (attempt_checked D),
    proceed_checked (S := S)]

theorem descend_checked : Checked Bit (descend D) := by certify_cost [tick_checked D]

theorem ask_checked : Checked Bit (ask D) := by
  unfold ask cursor
  certify_cost [test_expr,descend_checked D]

def query : Routine Bit (Work S × Keys) (Work S × Bool) :=
  ⟨ask D,ask_checked D⟩

end GMP.Panels.Stack
