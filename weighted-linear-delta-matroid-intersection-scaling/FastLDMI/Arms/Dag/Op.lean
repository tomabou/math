import FastLDMI.Arms.Dag.Tests

/-! # Primitive events used in the control rules

A local instruction reads or writes one scalar or reference, performs
one scalar arithmetic operation, compares two indices or takes a branch.
Each remaining constructor is an application of the scalar loop program
indicated in cost. Its value function is the index of that program.
No array expression is assigned a primitive cost.
-/
open Finset LDMI
namespace FastLDMI.Arms.Dag
open Micro

inductive Op (I K : Type)
  | read
  | write
  | jump
  | compare
  | add
  | mul
  | neg
  | div
  | unite (s t : Finset I)
  | minus (s t : Finset I)
  | remove (s : Finset I) (i : I)
  | insert (s : Finset I) (i : I)
  | group (A : Finset I) (φ : I → I) (i : I)
  | merge (φ : I → I) (w : Finset I) (k : I)
  | block (x : Symbol I K) (s : Finset I)
  | axpy (x y : Symbol I K) (i : I)
  | active (A : Finset I) (x : Symbol I K)
  | seek (s : Finset I) (x y : Symbol I K)
  | empty
  | full
  | identity

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K] [DecidableEq K]

def Kernel.constant (K : Type) [Field K] [DecidableEq K] (d : Axis I) (x : Bool) :
    Code K (4+d.len*5) (fun _ : Unit => if x then (univ : Finset I) else ∅) := by
  refine Code.asFunction (Code.mask d (.atom (.flag x))) ?_
  intro a;cases x <;> simp

def Op.cost (d : Order I) : Op I K → ℕ
  | .read | .write | .jump | .compare | .add | .mul | .neg => 1
  | .div => 3
  | .unite s t => (Kernel.unite K d.axis).time (s,t)
  | .minus s t => (Kernel.minus K d.axis).time (s,t)
  | .remove s i => (Kernel.remove K d.axis).time (s,i)
  | .insert s i => (Kernel.includeOne K d.axis).time (s,i)
  | .group A φ i => (Kernel.group K d.axis).time (A,φ,i)
  | .merge φ w k => (Kernel.merge K d.axis).time (φ,w,k)
  | .block x s => (Kernel.block K d.axis).time (x.r,s)
  | .axpy x y i => (Kernel.axpy K d.axis).time (x.r,-(x.r i/y.r i),y.r)
  | .active A x => (Kernel.active K d.axis).time (A,x.f,x.r)
  | .seek s x y => (Kernel.seek K d.axis).time (d.key,s,x.r,y.r)
  | .empty => (Kernel.constant K d.axis false).time ()
  | .full => (Kernel.constant K d.axis true).time ()
  | .identity => (Code.tab d.axis (Code.right K Unit I)).time ()

def rate (d : Order I) := 600 * (d.axis.len+1)

theorem Op.bound (d : Order I) (p : Op I K) : p.cost d ≤ rate d := by
  cases p <;> rw [cost] <;>
    first
    | exact (Code.bounded _ _).trans (by simp only [Kernel.width,rate];omega)
    | simp only [rate];omega

def bill (d : Order I) (ops : List (Op I K)) := (ops.map (Op.cost d)).sum

theorem bill_bound (d : Order I) (ops : List (Op I K)) :
    bill d ops ≤ rate d * ops.length := by
  induction ops with
  | nil => simp [bill]
  | cons a l ih =>
    simp only [bill,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ] at *
    exact (Nat.add_le_add (a.bound _) ih).trans_eq (Nat.add_comm _ _)

end FastLDMI.Arms.Dag
