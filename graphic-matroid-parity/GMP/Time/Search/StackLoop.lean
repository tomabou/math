import GMP.Structures.Auto
import GMP.Queries.Digit.Walk

/-!
# Compiling a bounded recursion with one recursive call

Each descent stores one fixed tuple of scalar return information.
The upward loop consumes these frames in reverse order. Both loops
are ordinary checked pseudocode, with one tape allocated at entry.
-/

namespace GMP.Search.StackLoop

open GMP.Cost GMP.Queries.Digit

variable {A X Y T : Type}

abbrev State (A X : Type) := ((ℕ × ℕ) × Array A) × X

variable (down : X → Run (A × X)) (leaf : X → Run Y) (up : A × Y → Run Y) (blank : A)

def push (z : State A X) : Run (State A X) :=
  Cost.bind (Cost.frame down z) fun a =>
  Cost.bind (Cost.add a.1.1.2 1) fun i =>
  Cost.bind (Cost.edit (((a.1.1.1,i),a.2.2),a.1.2) a.1.1.2 a.2.1) fun w =>
  ret ((w.1.1,w.2),w.1.2)

def pop (z : State A Y) : Run (State A Y) :=
  Cost.bind (Cost.sub z.1.1.2 1) fun i =>
  Cost.bind (Cost.read z.1.2 i blank) fun a =>
  Cost.frame up (((z.1.1.1,i),z.1.2),a,z.2)

def stage (n : ℕ) (z : State A X) : Run (State A Y) :=
  Cost.bind (Cost.loop n (fun _ => push down) z) fun a =>
  Cost.bind (Cost.frame leaf a) fun b =>
  Cost.loop n (fun _ => pop up blank) b

def core (z : State A X) : Run (State A Y) :=
  Cost.bind (Cost.loop z.1.1.1 (fun _ => push down) z) fun a =>
  Cost.bind (Cost.frame leaf a) fun b =>
  Cost.loop b.1.1.1 (fun _ => pop up blank) b

def run (w : ℕ × X) : Run Y :=
  Cost.bind (Cost.extend w w.1 blank) fun z =>
  Cost.bind (core down leaf up blank (((z.1.1,0),z.2),z.1.2)) fun r =>
  ret r.2

section Syntax

theorem push_checked (h : Checked Bit down) (s : Scalar Bit A) :
    Checked Bit (push down) := by
  unfold push
  certify_cost [h]

theorem pop_checked (h : Checked Bit up) (s : Scalar Bit A) :
    Checked Bit (pop up blank) := by
  unfold pop
  certify_cost [h]

theorem core_checked (s : Scalar Bit A) (p : Checked Bit down)
    (q : Checked Bit leaf) (r : Checked Bit up) :
    Checked Bit (core down leaf up blank) := by
  unfold core
  certify_cost [push_checked down p s,q,pop_checked up blank r s]

theorem run_checked (s : Scalar Bit A) (p : Checked Bit down)
    (q : Checked Bit leaf) (r : Checked Bit up) :
    Checked Bit (run down leaf up blank) := by
  unfold run
  certify_cost [core_checked down leaf up blank s p q r]

end Syntax

theorem push_eq (h i : ℕ) (a : Array A) (x : X) :
    let t := down x
    push down (((h,i),a),x) =
      ((((h,i+1),a.setIfInBounds i t.1.1),t.1.2),t.2+5) := by
  simp only [push,Cost.bind,Cost.frame,Cost.add,Cost.edit,Cost.write,ret]

theorem pop_eq (h i : ℕ) (a : Array A) (y : Y) (x : A) (ha : a[i]? = some x) :
    let t := up (x,y)
    pop up blank (((h,i+1),a),y) = ((((h,i),a),t.1),t.2+4) := by
  simp only [pop,Cost.bind,Cost.sub,Nat.add_sub_cancel,Cost.read,ha,Option.getD_some,Cost.frame,
    Prod.mk.injEq,true_and]
  omega

theorem constLoop (p : T → Run T) (n i : ℕ) (x : T) :
    Cost.loopFrom (fun _ => p) n i x = Cost.loop (n) (fun _ => p) x := by
  induction n generalizing i x with
  | zero => rfl
  | succ n ih =>
    rw [Cost.loopFrom,Cost.loop,Cost.loopFrom,ih (i+1),ih 1]

theorem loop_head (p : T → Run T) (n : ℕ) (x : T) :
    Cost.loop (n+1) (fun _ => p) x =
      let t := p x
      let y := Cost.loop n (fun _ => p) t.1
      (y.1,t.2+2+y.2) := by
  rw [Cost.loop,Cost.loopFrom,constLoop p n 1]

theorem stage_zero (z : State A X) :
    stage down leaf up blank 0 z = ((z.1,(leaf z.2).1),(leaf z.2).2+4) := by
  simp only [stage,Cost.loop,Cost.loopFrom,Cost.bind,Cost.frame,Prod.mk.injEq,true_and]
  omega

theorem stage_succ (n : ℕ) (z : State A X) :
    stage down leaf up blank (n+1) z =
      let a := push down z
      let b := stage down leaf up blank n a.1
      let c := pop up blank b.1
      (c.1,a.2+b.2+c.2+4) := by
  simp only [stage,loop_head (push down),Cost.loop_succ (fun _ => pop up blank),
    Cost.bind,Cost.frame,Prod.mk.injEq,true_and]
  omega

end GMP.Search.StackLoop

