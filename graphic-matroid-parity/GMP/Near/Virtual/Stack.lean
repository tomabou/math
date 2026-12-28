import GMP.Near.Virtual.Events

/-!
# Linking and recording the active stack

A single array is indexed by event id. Every event writes the new
stack top. The two other fields of an entrance are its parent and
its virtual depth. A probe has a slot outside the vertex table, so
its default vertex read produces no stack action.
-/

namespace GMP.Near.Virtual

open GMP.Cluster GMP.Cost GMP.Reduction.ArrayCode GMP.Near.Sample

abbrev Entry := ℕ × ℕ × ℕ
abbrev Journal := Array Entry
abbrev State := ℕ × Journal
abbrev Input := Tape × Array ℕ

def record (z : Journal) (e : ℕ) := z[e]?.getD (0,0,0)
def parent (z : Journal) (u : ℕ) := (record z (enter u)).1
def depth (z : Journal) (u : ℕ) := (record z (enter u)).2.1
def current (z : Journal) (e : ℕ) := (record z e).2.2

def nextDepth (z : Journal) (t : ℕ) := if t = 0 then 0 else depth z t+1

def next (a : Tape) (t : ℕ) (z : Journal) (e : ℕ) : Entry :=
  let u := e/2
  if idAt a u = 0 then (0,0,t) else
  if e%2 = 0 then (t,nextDepth z t,u) else (0,0,parent z u)

def changeTop (a : Tape) (w : State) (e : ℕ) : Run Entry :=
  Cost.bind (Cost.div e 2) fun u =>
  Cost.bind (Cost.read a u (0,0)) fun x =>
  branch (Cost.eq x.2 0) (fun _ => ret (0,0,w.1)) fun _ =>
  Cost.bind (Cost.mod e 2) fun r =>
  branch (Cost.eq r 0)
    (fun _ =>
      branch (Cost.eq w.1 0) (fun _ => ret (w.1,0,u)) fun _ =>
      Cost.bind (Cost.mul 2 w.1) fun p =>
      Cost.bind (Cost.read w.2 p (0,0,0)) fun y =>
      Cost.bind (Cost.add y.2.1 1) fun d =>
      ret (w.1,d,u))
    (fun _ =>
      Cost.bind (Cost.mul 2 u) fun p =>
      Cost.bind (Cost.read w.2 p (0,0,0)) fun y =>
      ret (0,0,y.1))

def step (i : ℕ) (x : Input) (w : State) :=
  Cost.bind (Cost.read x.2 i 0) fun e =>
  Cost.bind (changeTop x.1 w e) fun y =>
  Cost.edit (y.2.2,w.2) e y

def scan (x : Input) :=
  Cost.bind (size x.2) fun n =>
  Cost.bind (alloc n (0,0,0)) fun z =>
  loop n (fun i => step i x) (0,z)

section Syntax

variable {F : Type} [Field F] [DecidableEq F]

theorem exprChange : Expr F (fun z : Tape × State × ℕ => changeTop z.1 z.2.1 z.2.2) := by
  certify_cost

theorem checkedStep : Checked F (fun z : ℕ × Input × State =>
    keep z.2.1 (step z.1 z.2.1 z.2.2)) := by
  unfold step
  apply letKeep
  · certify_cost
  apply letKeep
  · have v : View F (fun z : (ℕ × Input × State) × ℕ =>
        (z.1.2.1.1,z.1.2.2,z.2)) := by certify_cost
    exact .input v exprChange
  have mv : Move F (fun z : ((ℕ × Input × State) × ℕ) × Entry =>
      (z.1.1.2.1,(z.1.2,z.2),z.1.1.2.2.2)) := by certify_cost
  have finish : Checked F (fun z : (ℕ × Entry) × Journal =>
      Cost.edit (z.1.2.2.2,z.2) z.1.1 z.1.2) := by certify_cost
  exact .input mv (.frame finish)

theorem checkedScan : Checked F (fun x => keep x (scan x)) := by
  have mk := Checked.extend (F := F) (X := Input × ℕ) (.pair .index (.pair .index .index))
    (.snd .arg) (.lit (.pair .index (.pair .index .index)) (0,0,0))
  have mv : Move F (fun z : (Input × ℕ) × Journal => (z.1,0,z.2)) := by certify_cost
  have check : Checked F (fun z : ℕ × (Input × ℕ) × State =>
      keep z.2.1 (step z.1 z.2.1.1 z.2.2)) := by
    have perm : Move F (fun z : ℕ × (Input × ℕ) × State =>
      (z.2.1.2,z.1,z.2.1.1,z.2.2)) := by certify_cost
    have finish : Move F (fun z : ℕ × Input × State => ((z.2.1,z.1),z.2.2)) := by certify_cost
    exact .output (.input perm (.frame checkedStep)) finish
  have work := checkedLoop (n := fun z : Input × ℕ => z.2)
    (body := fun i z => step i z.1) (.snd .arg) check
  have done := Checked.output (Checked.pipe (Checked.output mk mv) work) (.split .fst .arg)
  unfold scan
  apply letKeep
  · certify_cost
  exact done

end Syntax

theorem change_spec (a : Tape) (w : State) (e : ℕ) :
    (changeTop a w e).1 = next a w.1 w.2 e ∧ (changeTop a w e).2 ≤ 18 := by
  have get (a : Tape) (i : ℕ) : Cost.read a i (0,0) = (item a i,1) := rfl
  have read (z : Journal) (i : ℕ) : Cost.read z i (0,0,0) = (record z i,1) := rfl
  simp only [changeTop,next,Cost.bind,Cost.div,Cost.mul,Cost.mod,Cost.add,Cost.eq,branch,
    get,read,ret,parent,enter,nextDepth,depth,idAt]
  by_cases zero : (item a (e/2)).2 = 0 <;> by_cases even : e%2 = 0 <;>
    by_cases empty : w.1 = 0 <;> simp [zero,even,empty]

def advance (a : Tape) (w : State) (e : ℕ) : State :=
  let y := next a w.1 w.2 e
  (y.2.2,w.2.setIfInBounds e y)

theorem step_spec (a : Tape) (b : Array ℕ) (w : State) (i : ℕ) :
    (step i (a,b) w).1 = advance a w (load b i) ∧ (step i (a,b) w).2 ≤ 22 := by
  have get : Cost.read b i 0 = (load b i,1) := rfl
  obtain ⟨eq,cost⟩ := change_spec a w (load b i)
  simp only [step,advance,Cost.bind,get,eq,Cost.edit,Cost.write]
  exact ⟨trivial,by omega⟩

end GMP.Near.Virtual
