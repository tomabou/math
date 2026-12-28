import GMP.Time.Search.CliffStrip

/-!
# The four-pass algorithm on one marked path
-/

namespace GMP.Search.Cliff

open GMP.Cost GMP.Queries.Digit

abbrev Header (E : Type) := E × ℕ × ℕ
abbrev Params (E : Type) := Header E × ℕ
abbrev State (E : Type) := Params E × Log
abbrev Claim (E : Type) := State E × ℕ × Score × Zone
abbrev Hop (E : Type) := ℕ × State E

structure Oracle (E : Type) where
  jump : E × ℕ × ℕ → Run ℕ
  read : E × ℕ → Run Score
  jump_expr : Expr Bit jump
  read_expr : Expr Bit read
  rate : ℕ

variable {E : Type}

def pass (z : Claim E) : Run (State E) :=
  let w := (z.1.1.1,z.2.1)
  branch (Cost.eq z.2.2.1.2 z.1.1.1.2.2)
    (fun _ => Cost.frame Cost.appendCell (w,z.1.2,z.2.2.2))
    (fun _ => ret (w,z.1.2))

theorem pass_checked : Checked Bit (pass (E:=E)) := by
  certify_cost [show Checked Bit (Cost.appendCell (Y:=Zone)) from
    .appendCell (.scalar (.pair .bit (.pair .index .index)))]

namespace Oracle

variable (a : Oracle E)

def through (z : Hop E) : Run (State E) :=
  let w := z.2
  let x := w.1.2
  let e := w.1.1.1
  Cost.bind (a.jump (e,x,z.1)) fun y =>
  branch (Cost.eq y 0) (fun _ => ret w) fun _ =>
  Cost.bind (a.read (e,x)) fun f =>
  Cost.bind (a.read (e,y)) fun g =>
  branch (Cost.eq f.1 g.1) (fun _ => pass (w,y,f,false,x,z.1)) (fun _ => ret w)

def step (z : Hop E) : Run (State E) :=
  Cost.bind (Cost.add z.1 1) fun i =>
  Cost.bind (Cost.sub z.2.1.1.2.1 i) fun h => a.through (h,z.2)

def advance (z : State E) : Run (State E) :=
  let e := z.1.1.1
  Cost.bind (a.jump (e,z.1.2,0)) fun y =>
  branch (Cost.eq y 0) (fun _ => ret ((z.1.1,0),z.2)) fun _ =>
  Cost.bind (a.read (e,y)) fun g =>
  pass (z,y,g,true,y,0)

def scan (z : State E) : Run (State E) :=
  Cost.loop z.1.1.2.1 (fun i s => a.step (i,s)) z

def round (z : State E) : Run (State E) :=
  Cost.bind (a.scan z) a.advance

def traverse (z : State E) : Run (State E) :=
  Cost.loop 4 (fun _ => a.round) z

def run (z : Params E) : Run (E × Log) :=
  Cost.bind (Cost.extend z 0 (false,0,0)) fun w =>
  Cost.bind (a.traverse w) fun r => ret (r.1.1.1,r.2)

theorem through_checked : Checked Bit a.through := by
  unfold through
  certify_cost [a.jump_expr,a.read_expr,pass_checked (E:=E)]

theorem step_checked : Checked Bit a.step := by
  unfold step
  certify_cost [a.through_checked]

theorem advance_checked : Checked Bit a.advance := by
  unfold advance
  certify_cost [a.jump_expr,a.read_expr,pass_checked (E:=E)]

theorem scan_checked : Checked Bit a.scan := by
  unfold scan
  certify_cost [a.step_checked]

theorem round_checked : Checked Bit a.round := by
  unfold round
  certify_cost [a.scan_checked,a.advance_checked]

theorem traverse_checked : Checked Bit a.traverse := by
  unfold traverse
  certify_cost [a.round_checked]

theorem run_checked : Checked Bit a.run := by
  unfold run
  certify_cost [a.traverse_checked]

end Oracle

end GMP.Search.Cliff

