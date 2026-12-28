import GMP.Panels.Priming

/-!
# Selecting the actual copy at one global name

The decision reads one metadata record, two offsets and the
neighboring names stored in the current window. It scans the
sibling interval only at an exit.
-/

namespace GMP.Panels.Commit

open GMP.Cost GMP.Shell

abbrev Setup := Bool × Caption × ℕ
abbrev Variables := ℕ × Window ℕ

variable {S R : Type} {n : ℕ} (E : Staged S)

def complete (w : Window ℕ) (d start slot len : ℕ) (row simple : Bool) : Run Setup :=
  branch (ret row)
    (fun _ => ret (simple,((w.1,true,w.2.1,(false,w.2.2.2.1),(false,w.2.2.2.2)),start,slot),len))
    (fun _ => ret (simple,((d,false,w.2.1,(true,w.2.2.1.1),(true,w.2.2.1.2)),start,slot),len))

theorem complete_eq (w : Window ℕ) (start slot len : ℕ) (row simple : Bool) :
    complete w (w.1-1) start slot len row simple =
    ((simple,(w.form row,start,slot),len),1) := by cases row <;> rfl

def prepare (z : Book × Variables) : Run Setup :=
  let x := z.2.1
  let w := z.2.2
  Cost.bind (Cost.read z.1.1.1 x Meta.blank) fun m =>
  Cost.bind (Cost.read z.1.1.2 m.zeroId 0) fun start =>
  Cost.bind (Cost.add m.zeroId 1) fun next =>
  Cost.bind (Cost.read z.1.1.2 next 0) fun stop =>
  Cost.bind (Cost.sub stop start) fun len =>
  Cost.bind (Cost.mod x 2) fun slot =>
  Cost.bind (Cost.eq slot 0) fun even =>
  Cost.bind (Cost.conj m.entranceHigh even) fun row =>
  Cost.bind (Cost.lt m.kind 3) fun simple =>
  Cost.bind (Cost.sub w.1 1) fun d =>
  complete w d start slot len row simple

def resolve (z : (Book × S) × Variables) : Run ((Book × S) × ℕ) :=
  Cost.bind (prepare (z.1.1,z.2)) fun w =>
  branch (ret w.1) (fun _ => ret (z.1,z.2.1)) fun _ =>
  Cost.bind (frame E.prime.run ((z.1.1,w.2),z.1.2,w.2.1.1)) fun u =>
  let t := frame (sweep E.entry) (u.1.1.1,(u.1.1.2,u.2),u.1.2)
  ((((t.1.1,t.1.2.1.1),t.1.2.1.2),t.1.2.2),t.2)

theorem prepare_expr : Expr Bit prepare := by
  unfold prepare complete
  certify_cost

theorem resolve_checked : Checked Bit (resolve E) := by
  certify_cost [prepare_expr,
    Checked.frame (W := Book × Caption × ℕ) E.prime.checked,
    Checked.frame (W := Array Meta × Array ℕ) (sweep_checked E.entry)]

theorem prepare_eq (b : Book) (x : ℕ) (w : Window ℕ) :
    prepare (b,x,w) = ((decide ((b.info x).kind < 3),
      (Window.form w (b.row x),b.first x,x%2),b.count x),21) := by
  simp only [prepare,Cost.bind,Cost.read,Cost.add,Cost.sub,Cost.mod,Cost.eq,
    Cost.conj,Cost.lt,complete_eq]
  rfl

variable {b : Book} {x : Fin n} {s : S} {w : Window (Fin n)}

theorem resolve_direct (ok : b.simple x.val) :
    resolve E ((b,s),x.val,w.numbers) = (((b,s),x.val),23) := by
  unfold Book.simple at ok
  simp [resolve,prepare_eq,Cost.bind,branch,ret,ok]

theorem resolve_exit (shell : ¬ b.simple x.val) :
    let face := Window.form w (b.row x.val)
    let u := E.prime.run (s,Face.recode address face)
    let z := go E.entry u.1 b.2 (Face.recode address face,b.first x.val,x.val%2) (b.count x.val) 0
    resolve E ((b,s),x.val,w.numbers) =
      ((((b.1,z.1.1.1),z.1.2.1),z.1.2.2),u.2+z.2+24) := by
  unfold Book.simple at shell
  simp only [resolve,prepare_eq,Window.number_form,Cost.bind,branch,ret,shell,decide_false,
    Bool.false_eq_true,ite_false,frame,sweep_eq,Prod.mk.injEq,true_and]
  omega

end GMP.Panels.Commit
