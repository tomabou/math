import GMP.Panels.Transit

/-!
# The physical calls of a short inspection

The four individual contacts are followed by the sum contact.
Only this last call needs the two auxiliary-edge bits. A separate
two-call comparison serves a pair of private columns.
-/

namespace GMP.Panels.Short

open GMP.Cost Dispatch

variable {S : Type} (q : Directory S) (H : Tools S)

def simple : Routine Bit (S × Request) (S × Reply) where
  run p :=
    let z := H.cross.run p
    ((z.1.1,z.1.2.1),z.2)
  checked := .output H.cross.checked (.split .arg .fst)

def leftOff (p : Two) : Request := (p.1.1,0,exclude p.1.2)

def rightOff (p : Three) : Request := (p.1.1.1,1,exclude p.1.1.2)

def sumCall (p : S × Four) : Run (S × Evidence) :=
  let a := p.2
  let w := a.1.1.1.1
  let z := frame H.cross.run (a,p.1,w,2,free)
  ((z.1.2.1,z.1.1.1.1.1.1,z.1.1.1.1.1.2,z.1.1.1.1.2,z.1.1.1.2,z.1.1.2,z.1.2.2),z.2)

theorem left_view : View Bit leftOff := by
  unfold leftOff exclude
  certify_cost

theorem right_view : View Bit rightOff := by
  unfold rightOff exclude
  certify_cost

theorem sumCall_checked : Checked Bit (sumCall H) := by
  certify_cost [Checked.frame (W := Four) H.cross.checked]

def singles (p : S × Keys) : Run (S × Alert) :=
  Cost.bind (Dispatch.step (simple H) first p) fun a =>
  Cost.bind (Dispatch.step (simple H) Dispatch.next a) fun b =>
  Cost.bind (Dispatch.step (simple H) leftOff b) fun c =>
  Cost.bind (Dispatch.step (simple H) rightOff c) fun d =>
  Cost.bind (sumCall H d) (Short.finish decidePair)

theorem singles_checked : Checked Bit (singles H) :=
  .pipe (step_checked _ first_view)
    (.pipe (step_checked _ next_view)
      (.pipe (step_checked _ left_view)
        (.pipe (step_checked _ right_view)
          (.pipe (sumCall_checked H) (Short.finish_checked decidePair_expr)))))

def tryTwo (p : S × Keys) : Run (S × Alert) :=
  Cost.bind (frame q.seek.run (p.2,p.1,(p.2.1,p.2.2.2,p.2.2.1),3,free)) fun t =>
  Cost.bind (frame q.seek.run (t.2.2,t.2.1,t.1,3,free)) fun z =>
  Short.finish (fun a : Reply × Reply => dual a.1 a.2) (z.2.1,z.1,z.2.2)

theorem tryTwo_checked : Checked Bit (tryTwo q) := by
  certify_cost [Checked.frame (W := Keys) q.seek.checked,Checked.frame (W := Reply) q.seek.checked,
    Short.finish_checked (S := S) dual_expr]

def testSingle (a : Keys × Reply) : Run Alert :=
  examineL a.1 a.2 fun _ => unary a.2

theorem testSingle_expr : Expr Bit testSingle := by
  unfold testSingle examineL unary live issue lower eraseL none
  certify_cost

def trySingle (p : S × Keys) : Run (S × Alert) :=
  Cost.bind (Dispatch.step (simple H) first p) (Short.finish testSingle)

theorem trySingle_checked : Checked Bit (trySingle H) :=
  .pipe (step_checked _ first_view) (Short.finish_checked testSingle_expr)

def tryOne (p : S × Keys × ℕ) : Run (S × Alert) :=
  Cost.bind (q.seek.run (p.1,p.2.1,p.2.2,free))
    (Short.finish unary)

theorem tryOne_checked : Checked Bit (tryOne q) := by
  certify_cost [q.seek.checked,Short.finish_checked (S := S) unary_expr]

end GMP.Panels.Short
