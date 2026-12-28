import GMP.Panels.ShortPlan
import GMP.Time.Compose

/-!
# The short-regime controller

A task carries two indices, one depth, a main-task flag and one repair
request. For a unary inquiry the two indices coincide. No stack of
suspended repair requests is needed. The only stack is the buffer of
the proposed main trajectory, reusable after an interruption.
-/

namespace GMP.Panels.Short

open GMP.Cost Dispatch Stack Colors

abbrev Task := Keys × Bool × Issue
abbrev Flight (S : Type) := (Task × Desk S) × Buffer
abbrev Pending := ((Task × Buffer) × Store) × ℕ
abbrev Notice (S : Type) := Pending × S × Alert

variable {S : Type} (q : Directory S) (H : Tools S) (I : Inspect S)

def land (p : Flight S) : Run (Flight S × Bool) :=
  branch (ret p.1.1.2.1) (fun _ => ret (p,true)) fun _ =>
  let z := frame H.repair.run ((p.1.1,p.1.2.2,p.2),p.1.2.1,p.1.1.2.2)
  ((((z.1.1.1,z.1.2,z.1.1.2.1),z.1.1.2.2),true),z.2)

def move (p : Flight S) : Run (Flight S × Bool) :=
  let z := edit p p.1.1.1.1 p.1.1.1.2
  ((z.1,false),z.2)

def moveTo (p : Notice S) : Run (Flight S × Bool) :=
  let old := p.1.1.1.1
  let a := p.1.1.1.2
  let desk := (p.2.1,p.1.1.2)
  let tag := p.2.2.1
  let k := (p.1.2,tag.2)
  branch (Cost.eq tag.1 4)
    (fun _ => move (((k,old.2),desk),a))
    (fun _ => move (((k,false,p.2.2.2),desk),a))

def settle (p : Notice S) : Run (Flight S × Bool) :=
  let task := p.1.1.1.1
  let a := p.1.1.1.2
  let desk := (p.2.1,p.1.1.2)
  let z := frame (react q) ((task.1,a),desk,task.1,p.2.2.1)
  (((((z.1.1.1,false,none),z.1.2.1),z.1.1.2),true),z.2)

def follow (p : Notice S) : Run (Flight S × Bool) :=
  branch (lt p.2.2.1.1 4) (fun _ => settle q p) (fun _ => moveTo p)

def tick (p : Flight S) : Run (Flight S × Bool) :=
  let node := p.1.1
  let d := node.1.1
  branch (Cost.eq d 0) (fun _ => land H p) fun _ =>
  Cost.bind (sub d 1) fun k =>
  Cost.bind (frame I.run ((((node,p.2),p.1.2.2),k),p.1.2.1,k,node.1.2)) (follow q)

def sortie (p : ℕ × Flight S) : Run (Flight S) :=
  finiteUntil (fun z => tick q H I z.2) p

theorem land_checked : Checked Bit (land H) := by
  certify_cost [Checked.frame (W := Task × Store × Buffer) H.repair.checked]

theorem move_checked : Checked Bit (move (S := S)) := by certify_cost

theorem moveTo_checked : Checked Bit (moveTo (S := S)) := by
  certify_cost [move_checked (S := S)]

theorem settle_checked : Checked Bit (settle q) := by
  certify_cost [Checked.frame (W := Keys × Buffer) (react_checked q)]

theorem follow_checked : Checked Bit (follow q) := by
  certify_cost [settle_checked q,moveTo_checked (S := S)]

theorem tick_checked : Checked Bit (tick q H I) := by
  certify_cost [land_checked H,Checked.frame (W := Pending) I.checked,follow_checked q]

theorem sortie_checked : Checked Bit (sortie q H I) := by
  apply Checked.finiteUntil (body := fun z => tick q H I z.2)
  exact .input .snd (tick_checked q H I)

end GMP.Panels.Short
