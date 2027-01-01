import FastLDMI.Execution.Restore
import FastLDMI.Blocking.Pipe.Tree.Promote
import FastLDMI.Blocking.Pipe.Tree.Execute
import FastLDMI.Blocking.Pipe.Tree.CloseCost

/-! # Restore or drop a speculative stack

Use only the top pointer for each stack, including saved tails.
The projections in the exactness statements describe an encoding.
The procedures on the left do not apply those projections. -/

namespace FastLDMI.Blocking.Tree.Front
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Arms Arms.Dag Finset Control Numeric Numeric.Power
open MM (Result)
open MM.Schur (Sq)
noncomputable section

variable {K : Type} {N k b t m quota acc : ℕ} {X : Group N K}
  {ll rr : List (Group N K)} {axis : Axis (Fin N)} {g : Fin N → Fin N}
  {B : Sq K N} {S P : Finset (Fin N)} {u v i j : Fin N}
  {s : Stack N K} {f : Forecast N K}

open Archive
variable [Field K] [DecidableEq K] {d : Curve.Sizes}

def chest (y : Chest d K) : Chest d K := {y with stack := stack y.stack}
def movement (m : Movement d K) : Movement d K := {m with next := chest m.next}

@[simp] theorem chest_chest (y : Chest d K) : chest (chest y) = y := by simp [chest]
@[simp] theorem move_move (y : Movement d K) : movement (movement y) = y := by
  simp [movement]

def initial (d : Curve.Sizes) (A : Sq K d.capacity) (S : SetOf d)
    (ll : List (Group d.capacity K)) (z : Physical d.capacity K) (p b : ℕ) :=
  let r := push [] ll
  Result.mk (entered d A S r.value z p b)
    (formNode 0+callWith 2+r.cost+callWith 1+(clearArchive d K).cost+produce 3+produce 5)

theorem initial_exact (d : Curve.Sizes) (A : Sq K d.capacity) (S : SetOf d)
    (ll : List (Group d.capacity K)) (z : Physical d.capacity K) (p b : ℕ) :
    initial d A S ll z p b =
      ⟨chest (entered d A S (pushAll [] ll).value z p b),
        formNode 0+callWith 2+(pushAll [] ll).cost+callWith 1+
          (clearArchive d K).cost+produce 3+produce 5⟩ := by
  simp only [initial,push_new,List.reverse_nil]
  rfl

theorem execute_exact (d : Curve.Sizes) (A : Sq K d.capacity) (S : SetOf d)
    (ll : List (Group d.capacity K)) (z : Physical d.capacity K) (p b m n : ℕ) :
    callWith 1+(Physical.beginTable A).cost+callWith 7+m+fields 3+
      (initial d A S ll z p b).cost+callWith 8+n+produce 1 = executeTime d A ll m n := by
  simp only [initial_exact,executeTime,Nat.add_assoc]

def keep (a : Archive.State d K) (T : SetOf d) (m : Extract d.capacity K)
    (rr : List (Group d.capacity K)) (B : Sq K d.capacity)
    (b : ℕ) (z : Physical d.capacity K) (n : ℕ) :=
  let u := collectAwake a.active m.idle
  let h := push u.value rr
  let y : Chest d K := ⟨⟨h.value,b,z⟩,B,T,a,n⟩
  Result.mk (Movement.mk y m.mask 1) (fields 4+fields 3+callWith 2+u.cost+callWith 2+h.cost+
    produce 3+produce 5+produce 3)

theorem keep_exact (a : Archive.State d K) (T : SetOf d) (m : Extract d.capacity K)
    (rr : List (Group d.capacity K)) (B : Sq K d.capacity)
    (b : ℕ) (z : Physical d.capacity K) (n : ℕ) :
    keep a T (receipt m) rr B b z n =
      let u := promote a T m rr B b z n
      ⟨movement u.value,u.cost⟩ := by
  simp only [keep,receipt,push_new]
  rfl

def drop (y : Chest d K) (f : Forecast d.capacity K) (ans : Answer d K) :=
  let m := domain y.terms f.finish.path
  let j := truncate ans y.terms m.value
  let e := writeSet (N:=d.capacity) []
  let v : Chest d K := ⟨f.finish,y.scratch,y.terms,j.value,f.finish.date⟩
  Result.mk (Movement.mk v e.value 0)
    (fields 5+fields 2+fields 3+callWith 2+m.cost+callWith 3+j.cost+
      formNode 0+callWith 1+e.cost+produce 5+produce 3)

theorem drop_exact (y : Chest d K) (f : Forecast d.capacity K) (ans : Answer d K) :
    drop (chest y) (forecast f) ans =
      ⟨movement (crop y f ans).value,(crop y f ans).cost⟩ := rfl

def sync (d : Curve.Sizes) (S P : SetOf d) (ll : List (Group d.capacity K))
    (s : Sheet d.capacity) (z : Physical d.capacity K) :=
  let t := Tree.subtract S P
  let m := domain t.value ll
  let j : Archive.Shift d (Index d) (Index d) K := ⟨z.table,sheetLens s,m.value⟩
  Result.mk (t.value,j) (callWith 2+t.cost+callWith 2+m.cost+fields 2+produce 3+produce 2)

theorem sync_exact (d : Curve.Sizes) (S P : SetOf d) (ll : List (Group d.capacity K))
    (s : Sheet d.capacity) (z : Physical d.capacity K) :
    sync d S P ll.reverse s z = synchronized d S P ll s z := rfl

theorem done_exact (a : Axis (Index d)) (θ : MM.Kernels) (y : Chest d K) (goal : ℕ) :
    finalPart a θ (chest y) goal = finalPart a θ y goal := rfl

theorem exhausted (y : Chest d K) : (chest y).stack.path = [] ↔ y.stack.path = [] := by
  simp [chest,stack]

end
end FastLDMI.Blocking.Tree.Front
