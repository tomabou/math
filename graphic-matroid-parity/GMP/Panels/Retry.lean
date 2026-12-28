import GMP.Panels.RunFlight

/-!
# Retrying a root after a short-regime interruption
-/

namespace GMP.Panels.Short

open GMP.Cost Colors Dispatch Stack

abbrev State (S : Type) := Keys × Work S × Bool

variable {S : Type} (q : Directory S) (H : Tools S) (I : Inspect S)

def start (p : Work S × Keys) : Run (Flight S) :=
  Cost.bind (add p.2.1 1) fun len =>
  Cost.bind (edit ((len,((p.2,true,none),p.1.1)),p.1.2) p.2.1 p.2.2) fun z =>
  sortie q H I (z.1.1,z.1.2,z.2)

def once (p : State S) : Run (State S × Bool) :=
  branch (test (p.2.1.1.2,p.1.2)) (fun _ =>
    let z := frame (start q H I) (p.1,p.2.1,p.1)
    let hit := z.1.2.1.1.2.1
    (((z.1.1,(z.1.2.1.2,z.1.2.2),hit),hit),z.2))
    (fun _ => ret ((p.1,p.2.1,false),true))

def repeats (p : ℕ × State S) : Run (State S) :=
  finiteUntil (fun z => once q H I z.2) p

def ask (p : Work S × Keys) : Run (Work S × Bool) :=
  Cost.bind (size p.1.1.2.1) fun width =>
  Cost.bind (mul 3 width) fun base =>
  Cost.bind (add base 1) fun fuel =>
  let z := repeats q H I (fuel,p.2,p.1,false)
  (z.1.2,z.2)

theorem start_checked : Checked Bit (start q H I) := by
  certify_cost [sortie_checked q H I]

theorem once_checked : Checked Bit (once q H I) := by
  certify_cost [test_expr,Checked.frame (W := Keys) (start_checked q H I)]

theorem repeats_checked : Checked Bit (repeats q H I) := by
  apply Checked.finiteUntil (body := fun z => once q H I z.2)
  exact .input .snd (once_checked q H I)

theorem ask_checked : Checked Bit (ask q H I) := by certify_cost [repeats_checked q H I]

def round (p : Work S × Keys) : Run (Flight S) :=
  runFrom q H I p.2.1 p.2.2 (true,none) p.1.1
    (p.1.2.setIfInBounds p.2.1 p.2.2) (p.2.1+1) 0

def continueFrom (w : Work S) (k : Keys) (fuel index : ℕ) :=
  untilFrom (fun _ => once q H I) fuel index (k,w,false)

variable {n : ℕ} {u : Front (Fin n)} {i j : Fin n} {s : Desk S}
  (a : Buffer) (h fuel index : ℕ)

theorem no_request (rep : Rep u s.2) (no : ¬ u.Request i j) :
    continueFrom q H I (s,a) (h,i.val,j.val) (fuel+1) index =
      (((h,i.val,j.val),(s,a),false),14) := by
  have miss := mt (rep.test i j).mp no
  simp only [continueFrom,untilFrom,once,branch,test_cost,miss,Bool.false_eq_true,ite_false,
    ret,ite_true]

theorem start_eq (w : Work S) (k : Keys) :
    let t := round q H I (w,k)
    start q H I (w,k) = (t.1,t.2+4) := by
  simp only [start,Cost.bind,add,edit,write,sortie,finiteUntil,repeatUntil,round,runFrom,
    Prod.mk.injEq,true_and]
  change 1 + (1 + (round q H I (w,k)).2 + 1) + 1 = (round q H I (w,k)).2 + 4
  omega

theorem once_eq (rep : Rep u s.2) (req : u.Request i j) :
    let k := (h,i.val,j.val)
    let z := round q H I ((s,a),k)
    let hit := z.1.1.1.2.1
    once q H I (k,(s,a),false) = (((k,(z.1.1.2,z.1.2),hit),hit),z.2+16) := by
  have yes := (rep.test i j).mpr req
  simp only [once,branch,yes,ite_true,test_cost,frame,start_eq,Prod.mk.injEq,true_and]
  omega

theorem found (rep : Rep u s.2) (req : u.Request i j)
    (hit : (round q H I ((s,a),h,i.val,j.val)).1.1.1.2.1 = true) :
    let k := (h,i.val,j.val)
    let z := round q H I ((s,a),k)
    continueFrom q H I (s,a) k (fuel+1) index =
      ((k,(z.1.1.2,z.1.2),true),z.2+18) := by
  dsimp only
  rw [continueFrom,untilFrom,once_eq q H I _ _ rep req]
  simp only [hit,ite_true]

theorem interrupted (rep : Rep u s.2) (req : u.Request i j)
    (no : (round q H I ((s,a),h,i.val,j.val)).1.1.1.2.1 = false) :
    let k := (h,i.val,j.val)
    let z := round q H I ((s,a),k)
    let next := continueFrom q H I (z.1.1.2,z.1.2) k fuel (index+1)
    continueFrom q H I (s,a) k (fuel+1) index = (next.1,z.2+19+next.2) := by
  dsimp only
  rw [continueFrom,untilFrom,once_eq q H I _ _ rep req]
  simp only [no,Bool.false_eq_true,ite_false]
  rfl

theorem ask_eq (w : Work S) (k : Keys) :
    let z := continueFrom q H I w k (3*w.1.2.1.size+1) 0
    ask q H I (w,k) = (z.1.2,z.2+6) := by
  simp only [ask,Cost.bind,size,mul,add,repeats,finiteUntil,repeatUntil,continueFrom,
    Prod.mk.injEq,true_and]
  let z := continueFrom q H I w k (3*w.1.2.1.size+1) 0
  change 1 + (1 + (1 + z.2 + 1) + 1) + 1 = z.2+6
  omega

end GMP.Panels.Short
