import GMP.Time.Search.VEBScalar

/-!
# An insertion follows one descending path

Each iteration either creates a singleton and descends into its
summary or descends into a previously occupied cluster. The zero
address marks a finished insertion.
-/

namespace GMP.Search.VEB

open GMP.Cost GMP.Queries.Digit

abbrev Register := Array ℕ × Sparse

abbrev Job := Register × ℕ × ℕ × ℕ

def ready (z : ℕ × ℕ) :=
  Cost.bind (Cost.add z.2 1) fun k =>
  Cost.bind (Cost.eq z.1 k) fun same =>
  Cost.bind (Cost.eq z.1 0) fun empty =>
  Cost.disj same empty

def unfilled (w : Job × ℕ × ℕ) : Run Job :=
  let z := w.1
  Cost.bind (Cost.frame rise ((z.1.1,z.2),z.1.2,w.2)) fun r =>
  ret ((r.1.1,r.2),r.1.2)

def descend (z : Job) : Run Job :=
  let h := z.2.1
  let p := z.2.2.1
  let x := z.2.2.2
  Cost.bind (Cost.read z.1.1 h 0) fun B =>
  Cost.bind (Cost.div x B) fun i =>
  Cost.bind (Cost.mod x B) fun j =>
  Cost.bind (child (p,B,i)) fun q =>
  Cost.bind (Sparse.probe (z.1.2,q)) fun l =>
  branch (Cost.eq l 0)
    (fun _ => Cost.bind (Cost.add p 2) fun u => unfilled ((z.1,h,u,i),q,j))
    (fun _ => ret (z.1,h,q,j))

def takeStep (z : Job) : Run Job :=
  let p := z.2.2.1
  let x := z.2.2.2
  Cost.bind (Cost.sub z.2.1 1) fun h =>
  Cost.bind (Sparse.probe (z.1.2,p)) fun l =>
  Cost.bind (Cost.frame rise ((z.1.1,h,p,x,l),z.1.2,p,x)) fun a =>
  branch (ready (a.1.2.2.2.2,a.1.2.2.2.1))
    (fun _ => ret ((a.1.1,a.2),0,0,0))
    (fun _ =>
      Cost.bind (pending (a.1.2.2.2.2,a.1.2.2.2.1)) fun y =>
      descend ((a.1.1,a.2),a.1.2.1,a.1.2.2.1,y))

def updateStep (z : Job) : Run Job :=
  branch (Cost.eq z.2.2.1 0) (fun _ => ret z) (fun _ => takeStep z)

def finalize (z : Job) : Run Register :=
  branch (Cost.eq z.2.2.1 0) (fun _ => ret z.1) (fun _ => Cost.frame rise (z.1.1,z.1.2,z.2.2))

def work (h : ℕ) (z : Job) : Run Register :=
  Cost.bind (Cost.loop h (fun _ => updateStep) z) finalize

def addKey (z : Job) : Run Register := work z.2.1 z

theorem ready_expr : Expr Bit ready := by certify_cost

theorem unfilled_checked : Checked Bit unfilled := by certify_cost [rise_checked]

theorem descend_checked : Checked Bit descend := by
  certify_cost [child_expr,Sparse.probe_checked (F:=Bit),unfilled_checked]

theorem takeStep_checked : Checked Bit takeStep := by
  certify_cost [Sparse.probe_checked (F:=Bit),rise_checked,ready_expr,pending_expr,descend_checked]

theorem updateStep_checked : Checked Bit updateStep := by certify_cost [takeStep_checked]

theorem finalize_checked : Checked Bit finalize := by certify_cost [rise_checked]

theorem addKey_checked : Checked Bit addKey := by
  unfold addKey work
  certify_cost [updateStep_checked,finalize_checked]

end GMP.Search.VEB

