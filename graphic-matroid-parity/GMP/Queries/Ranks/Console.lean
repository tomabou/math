import GMP.Queries.Ranks.Compare

/-!
# Scalar routines and their arguments

The stored state includes the packet of shape parameters and the actual
date. The color channel and request are temporarily installed for each
query. The dates in a cut request are the reference date and the index
of the pivot that supplied the cut.
-/

namespace GMP.Queries.Ranks

open GMP.Cost GMP.Structures
open Levels Channels
open Anchor (Item Tuple tokens Within)
open Keys (Bit)

variable {R E V : Type} {d b c t L h : ℕ} {v : Kind}
open GMP.Panels.Dispatch (Request)
open GMP.Structures.Generation (WithState)
variable {a h' k : ℕ}

abbrev Console (E : Type) := (Schedule.Packet × ℕ) × E
abbrev Env (E : Type) := ℕ × Request × Console E
abbrev RowAt (R : Type) := ℕ × Item R
abbrev ColAt := ℕ × ℕ × Request
abbrev CutAt := ℕ × ℕ × ℕ × ℕ

def pack (x : Schedule.Packet) (i c : ℕ) (r : Request) (y : E) : Env E :=
  (c,r,(x,i),y)

def clock (s : Env E) := ret s.2.2.1

def shift (s : Env E) : Run (Env E) :=
  Cost.bind (Cost.add s.2.2.1.2 1) fun t =>
  ret (s.1,s.2.1,(s.2.2.1.1,t),s.2.2.2)

theorem clock_expr : Expr Bit (clock (E := E)) := by certify_cost
theorem shift_checked : Checked Bit (shift (E := E)) := by certify_cost

structure Port (R E : Type) (d b : ℕ) where
  row : WithState E (RowAt R) (Tuple (d+1))
  col : WithState E ColAt (Tuple b)
  mark : WithState E CutAt ℕ
  getRow : Checked Bit row
  getCol : Checked Bit col
  getMark : Checked Bit mark
  rate : ℕ → ℕ
  poly : Poly rate

namespace Port

variable (p : Port R E d b)

def label (v : Kind) : Supply.Labeler (Env E) R d :=
  fun s =>
  let z := frame p.row ((s.1.1,s.1.2.1,s.1.2.2.1),s.1.2.2.2,Schedule.atOpen v s.1.2.2.1.2,s.2)
  (((z.1.1.1,z.1.1.2.1,z.1.1.2.2,z.1.2.1),z.1.2.2),z.2)

def key (s : Env E × ℕ) : Run (Env E × Anchor.Request b) :=
  let z := frame p.col ((s.1.1,s.1.2.1,s.1.2.2.1),s.1.2.2.2,s.2,s.1.1,s.1.2.1)
  (((z.1.1.1,z.1.1.2.1,z.1.1.2.2,z.1.2.1),z.1.1.1,z.1.2.2),z.2)

def event (s : Env E × CutAt) : Run (Env E × ℕ) :=
  let z := frame p.mark ((s.1.1,s.1.2.1,s.1.2.2.1),s.1.2.2.2,s.2)
  (((z.1.1.1,z.1.1.2.1,z.1.1.2.2,z.1.2.1),z.1.2.2),z.2)

def cut (s : Env E × ℕ × ℕ × ℕ) :=
  p.event (s.1,s.2.1,s.1.2.2.1.2,s.2.2)

def prior (s : Env E × ℕ × ℕ) :=
  Cost.bind (Cost.div s.2.2 Bounds.arity) fun i =>
  Cost.bind (Cost.mod s.2.2 Bounds.arity) fun j =>
  p.event (s.1,0,i,s.2.1,j)

theorem label_checked (v : Kind) : Checked Bit (p.label v) := by
  cases v <;> unfold label <;> simp only [Schedule.atOpen] <;> certify_cost [p.getRow]

theorem key_checked : Checked Bit p.key := by certify_cost [p.getCol]
theorem event_checked : Checked Bit p.event := by certify_cost [p.getMark]
theorem cut_checked : Checked Bit p.cut := by certify_cost [p.event_checked]
theorem prior_checked : Checked Bit p.prior := by certify_cost [p.event_checked]

end Port
end GMP.Queries.Ranks
