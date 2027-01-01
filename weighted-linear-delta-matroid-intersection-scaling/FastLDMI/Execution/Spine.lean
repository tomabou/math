import FastLDMI.Blocking.Pipe.Tree.Project

/-! # The stack with its newest element at the front

The algorithm stores a list by its head pointer. These transformations are
changes of representation in the proof. The insertion procedure `push`
below uses one cons per newly supplied group and never traverses the old
stack. A saved trial keeps the same pointer to the tail. -/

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

def stack (s : Stack N K) : Stack N K := ⟨s.path.reverse,s.date,s.table⟩
def trial (r : Trial N K) : Trial N K := ⟨r.path.reverse,r.left,r.right,r.date⟩
def record : Record N K → Record N K
  | .ask r => .ask (trial r)
  | .retire a d => .retire a d
def forecast (f : Forecast N K) : Forecast N K := ⟨f.records.map record,stack f.finish⟩

@[simp] theorem stack_stack (s : Stack N K) : stack (stack s) = s := by simp [stack]
@[simp] theorem trial_trial (r : Trial N K) : trial (trial r) = r := by simp [trial]
@[simp] theorem record_record (a : Record N K) : record (record a) = a := by cases a <;> simp [record]
@[simp] theorem forecast_forecast (f : Forecast N K) : forecast (forecast f) = f := by
  simp [forecast,List.map_map,Function.comp_def]

theorem newest (X : Group N K) (ll : List (Group N K)) (b : ℕ) (z : Physical N K) :
    stack ⟨ll++[X],b,z⟩ = (⟨X::ll.reverse,b,z⟩ : Stack N K) := by
  simp [stack]

theorem expose (X : Group N K) (ll : List (Group N K)) (b : ℕ) (z : Physical N K) :
    stack ⟨X::ll,b,z⟩ = (⟨ll.reverse++[X],b,z⟩ : Stack N K) := by
  simp [stack]

theorem prepend (f : Forecast N K) (X : Group N K) (b : ℕ) :
    forecast (f.prepend X b) = (forecast f).prepend X b := rfl
theorem post (f : Forecast N K) (X : Group N K) (r : Trial N K) :
    forecast (f.post X r) = (forecast f).post X (trial r) := rfl
theorem empty (s : Stack N K) : forecast (.empty s) = .empty (stack s) := rfl

/-- `top` is the old stack in physical order. The second argument is in
insertion order. Only the second argument is inspected. -/
def push (top : List (Group N K)) : List (Group N K) → Result (List (Group N K))
  | [] => ⟨top,readNode 0+produce 1⟩
  | X::xs =>
    let z := push (X::top) xs
    ⟨z.value,readNode 2+formNode 2+callWith 2+z.cost+produce 1⟩

theorem push_eq (ll rr : List (Group N K)) :
    push ll.reverse rr =
      ⟨(pushAll ll rr).value.reverse,(pushAll ll rr).cost⟩ := by
  induction rr generalizing ll with
  | nil => rfl
  | cons X rr ih =>
    have e := ih (ll++[X])
    rw [List.reverse_append,List.reverse_singleton,List.singleton_append] at e
    rw [push,e,pushAll]

theorem push_new (ll rr : List (Group N K)) :
    push ll rr = ⟨(pushAll ll.reverse rr).value.reverse,(pushAll ll.reverse rr).cost⟩ := by
  simpa only [List.reverse_reverse] using push_eq ll.reverse rr

theorem push_time (ll rr : List (Group N K)) :
    (push ll rr).cost = 4 + rr.length * 16 := by
  induction rr generalizing ll with
  | nil => rfl
  | cons X rr ih =>
    simp only [push,ih,List.length_cons,Nat.succ_mul]
    scalar_charges

def grow (top rr : List (Group N K)) (t : ℕ) :=
  inspectStack 2+test1+fields 3+callWith 7+t+callWith 2+(push top rr).cost+
  arith1+produce 3+callWith 7+fields 2+formNode 2+formNode 2+produce 2

theorem grow_eq (ll rr : List (Group N K)) (t : ℕ) :
    grow ll.reverse rr t = growWork ll rr t := by
  simp only [grow,push_eq,growWork]

end
end FastLDMI.Blocking.Tree.Front
