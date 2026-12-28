import GMP.Structures.Auto
import GMP.Queries.Digit.Walk

/-!
# Collecting the output of a terminating sequence of scalar decisions
-/

namespace GMP.Search.Mini

open GMP.Cost GMP.Queries.Digit

namespace Drain

variable {E S O : Type}

abbrev Data (E S : Type) := ℕ × E × S
abbrev Tape (E S O : Type) := Data E S × Array O
abbrev Reply (S O : Type) := (S × O) × Bool
abbrev Decide (E S O : Type) := E × S → Run (Reply S O)

variable (p : Decide E S O) (blank : O)

def body (z : Tape E S O) : Run (Tape E S O × Bool) :=
  Cost.bind (p z.1.2) fun w =>
  let u := (z.1.1,z.1.2.1,w.1.1)
  branch (ret w.2) (fun _ => ret ((u,z.2),true)) fun _ =>
  Cost.bind (Cost.frame Cost.appendCell (u,z.2,w.1.2)) fun v => ret (v,false)

def drain (z : Tape E S O) :=
  Cost.repeatUntil z.1.1 (fun _ => body p) z

def run (z : Data E S) : Run ((E × S) × Array O) :=
  Cost.bind (Cost.extend z 0 blank) fun w =>
  Cost.bind (drain p w) fun v => ret (v.1.2,v.2)

theorem body_checked (h : Expr Bit p) (s : Scalar Bit S) (o : Scalar Bit O) :
    Checked Bit (body p) := by
  unfold body

  certify_cost [h,show Checked Bit (Cost.appendCell (Y:=O)) from .appendCell (.scalar o)]

theorem drain_checked (h : Expr Bit p) (s : Scalar Bit S) (o : Scalar Bit O) :
    Checked Bit (drain p) := by
  unfold drain
  certify_cost [body_checked p h s o]

theorem run_checked (h : Expr Bit p) (s : Scalar Bit S) (o : Scalar Bit O) :
    Checked Bit (run p blank) := by
  unfold run
  certify_cost [drain_checked p h s o]

variable {i d : ℕ} {e : E} {x y : S} {a : Array O} {o : O}

theorem body_out (h : p (e,x) = (((y,o),false),d)) :
    body p ((i,e,x),a) = ((((i,e,y),a.push o),false),d+7) := by
  simp [body,Cost.bind,h,branch,ret,Cost.frame,Cost.appendCell]

theorem body_done (h : p (e,x) = (((y,o),true),d)) :
    body p ((i,e,x),a) = ((((i,e,y),a),true),d+2) := by
  simp [body,Cost.bind,h,branch,ret]

end Drain

end GMP.Search.Mini

