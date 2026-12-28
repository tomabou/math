import GMP.Time.Search.Actual
import GMP.Time.Search.Harvest

/-!
# A paid two-way merge

Cursors point to the first remaining name in each trimmed stack.
On a tie the high stack is chosen. The result is an array, extended
one cell at a time. The input arrays are preserved for further use.
-/

namespace GMP.Search.Climb.Blend

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input

abbrev Clock := ℕ × ℕ
abbrev Stamps := Array Clock
abbrev Keys := Stamps × Array ℕ
abbrev Cursor := (ℕ × ℕ) × Array ℕ
abbrev Source := Keys × Cursor × Cursor
abbrev State := (ℕ × Source) × Array ℕ

def notLater (x y : Clock) := x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 ≤ y.2

instance (x y : Clock) : Decidable (notLater x y) := by unfold notLater; infer_instance

def earlierAt (w : Clock × Clock) : Run Bool :=
  Cost.bind (Cost.lt w.1.1 w.2.1) fun a =>
  Cost.bind (Cost.eq w.1.1 w.2.1) fun b =>
  Cost.bind (Cost.le w.1.2 w.2.2) fun c =>
  Cost.bind (Cost.conj b c) fun d =>
  Cost.disj a d

theorem earlierAt_checked : Expr Bit earlierAt := by certify_cost

theorem earlierAt_eq (x y : Clock) : earlierAt (x,y) = (decide (notLater x y),9) := by
  simp only [earlierAt,Cost.bind,Cost.lt,Cost.eq,Cost.le,Cost.conj,Cost.disj,Prod.mk.injEq]
  refine ⟨Bool.eq_iff_iff.mpr ?_,trivial⟩
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  rfl

def stamp (t : Stamps) (x : ℕ) := t[x]?.getD (0,0)

def parentKey (t : Keys) (x : ℕ) := stamp t.1 (t.2[x]?.getD 0)

def readKey (w : Keys × ℕ) : Run Clock :=
  Cost.bind (Cost.read w.1.2 w.2 0) fun x =>
  Cost.read w.1.1 x (0,0)

theorem readKey_checked : Expr Bit readKey := by certify_cost

theorem readKey_eq (t : Keys) (x : ℕ) : readKey (t,x) = (parentKey t x,3) := rfl

def head (a : Cursor) := a.2[a.1.1]?.getD 0

def advance (a : Cursor) : Cursor := ((a.1.1+1,a.1.2),a.2)

def choose (z : Source) : Run Bool :=
  let a := z.2.1
  let b := z.2.2
  branch (Cost.lt a.1.1 a.1.2)
    (fun _ => branch (Cost.lt b.1.1 b.1.2)
      (fun _ => Cost.bind (Cost.read a.2 a.1.1 0) fun x =>
        Cost.bind (Cost.read b.2 b.1.1 0) fun y =>
        Cost.bind (readKey (z.1,x)) fun p =>
        Cost.bind (readKey (z.1,y)) fun q =>
        earlierAt (q,p))
      (fun _ => ret true))
    (fun _ => ret false)

theorem choose_checked : Expr Bit choose := by certify_cost [readKey_checked,earlierAt_checked]

def pick (t : Keys) (a b : Cursor) : Bool :=
  if a.1.1 < a.1.2 then
    if b.1.1 < b.1.2 then decide (notLater (parentKey t (head b)) (parentKey t (head a)))
    else true
  else false

theorem choose_spec (t : Keys) (a b : Cursor) :
    (choose (t,a,b)).1 = pick t a b ∧ (choose (t,a,b)).2 ≤ 25 := by
  by_cases ha : a.1.1 < a.1.2 <;> by_cases hb : b.1.1 < b.1.2 <;>
    simp [choose,branch,ret,Cost.bind,readKey_eq,earlierAt_eq,Cost.read,
      Cost.lt,ha,hb,pick,head]
  rfl

theorem append_checked : Checked Bit (Cost.appendCell (Y := ℕ)) := .appendCell (.scalar .index)

def tick (w : ℕ × State) : Run State :=
  let a := w.2.1.2.2.1
  let b := w.2.1.2.2.2
  branch (choose w.2.1.2)
    (fun _ => Cost.bind (Cost.read a.2 a.1.1 0) fun x =>
      Cost.bind (Cost.add a.1.1 1) fun j =>
      Cost.frame Cost.appendCell
        ((w.2.1.1,w.2.1.2.1,((j,a.1.2),a.2),b),w.2.2,x))
    (fun _ => Cost.bind (Cost.read b.2 b.1.1 0) fun y =>
      Cost.bind (Cost.add b.1.1 1) fun j =>
      Cost.frame Cost.appendCell
        ((w.2.1.1,w.2.1.2.1,a,((j,b.1.2),b.2)),w.2.2,y))

theorem tick_checked : Checked Bit tick := by certify_cost [choose_checked,append_checked]

theorem tick_spec (i N : ℕ) (t : Keys) (a b : Cursor) (d : Array ℕ) :
    (tick (i,(N,t,a,b),d)).1 =
      (if pick t a b then ((N,t,advance a,b),d.push (head a))
        else ((N,t,a,advance b),d.push (head b))) ∧
    (tick (i,(N,t,a,b),d)).2 ≤ 34 := by
  obtain ⟨e,h⟩ := choose_spec t a b
  cases q : pick t a b <;>
    simp [tick,branch,e,q,Cost.read,Cost.add,Cost.bind,Cost.frame,Cost.appendCell,advance,head] <;>
    omega


def combine (z : Source) : Run (Source × Array ℕ) :=
  Cost.bind (Cost.add z.2.1.1.2 z.2.2.1.2) fun N =>
  Cost.bind (ret (N,z)) fun zz =>
  Cost.bind (Cost.extend zz 0 (0 : ℕ)) fun s =>
  Cost.bind (Cost.loop s.1.1 (fun i w => tick (i,w)) s) fun w =>
  ret (w.1.2,w.2)

theorem combine_checked : Checked Bit combine := by certify_cost [tick_checked]

end GMP.Search.Climb.Blend
