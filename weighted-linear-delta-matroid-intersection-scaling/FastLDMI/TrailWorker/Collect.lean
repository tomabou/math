import FastLDMI.TrailSteps
import FastLDMI.Arms.TJ.Cull.Columns

/-! Publication. The right subtree runs first and its list pointer becomes the tail for the left subtree. -/

namespace FastLDMI.TrailWorker
open LDMI Arms Arms.Dag Arms.TF Arms.TJ Arms.TJ.Cull Steps TrailSteps
open scoped FastLDMI.TrailSteps
noncomputable section

variable {I K : Type}

def prepend {A : Type} (x : A) (l : List A) : Evaluation (List A) := do
  let a ← save x
  let b ← save l
  pure (a::b)

def say (tag : I × I) (e : Dag.Term I K) (m : List (Dag.Mark I K))
    (tail : List (Dag.Label I K)) : Evaluation (List (Dag.Label I K)) := do
  dispatch
  let a ← load tag
  let b ← load e
  let c ← load m
  let d ← load tail
  let p ← save b
  let q ← save c
  let x ← save a
  let y ← save (Dag.Card.mk p q)
  prepend (x,y) d

def addMark (i : I) (p : Script I K) (m : List (Dag.Mark I K)) :
    Evaluation (Script I K × List (Dag.Mark I K)) := do
  dispatch
  let j ← load i
  let q ← load p
  let l ← load m
  let a ← save j
  let b ← save (Dag.Mark.add a)
  let c ← prepend b l
  jump
  pure (q,c)

def climb (s : Finset I) (x : Symbol I K) (p : Script I K) (m : List (Dag.Mark I K)) :
    Evaluation (Script I K × List (Dag.Mark I K)) := do
  dispatch
  let f ← load s
  let y ← load x
  let q ← load p
  let l ← load m
  let a ← save f
  let b ← save y
  let w ← save (Dag.Mark.climb a b)
  let c ← prepend w l
  jump
  pure (q,c)

def publish (tag : I × I) : Script I K → List (Dag.Mark I K) →
    List (Dag.Label I K) → Evaluation (List (Dag.Label I K))
  | .empty,_,tail => do dispatch; load tail
  | .say e,m,tail => say tag e m tail
  | .fork p q,m,tail =>
    let a := load p
    let b := load q
    let r := publish tag b.value m tail
    let t := load r.value
    let l := publish tag a.value m t.value
    let o := load l.value
    ⟨o.value,dispatch.events ++ a.events ++ b.events ++ jump.events ++ r.events ++
      t.events ++ jump.events ++ l.events ++ o.events⟩
  | .add i p,m,tail =>
    let a := addMark i p m
    let y := publish tag a.value.1 a.value.2 tail
    let o := load y.value
    ⟨o.value,a.events ++ y.events ++ o.events⟩
  | .lift s x p,m,tail =>
    let a := climb s x p m
    let y := publish tag a.value.1 a.value.2 tail
    let o := load y.value
    ⟨o.value,a.events ++ y.events ++ o.events⟩
termination_by structural p _ _ => p

theorem publish_eq (tag : I × I) (p : Script I K) (m : List (Dag.Mark I K))
    (tail : List (Dag.Label I K)) : measure (publish tag p m tail) = p.emit tag m tail := by
  induction p generalizing m tail with
  | empty | say => rfl
  | fork p q hl hr =>
    rw [publish,Script.emit,← hr,← hl]
    apply measure_eq
    refine ⟨rfl,?_⟩
    dsimp only
    simp only [List.length_append,TrailSteps.load,dispatch,jump,List.length_cons,List.length_nil,TrailSteps.measure]
    change _ = 8 + _ + _
    omega
  | add i p ih =>
    rw [publish,Script.emit,← ih]
    apply measure_eq
    refine ⟨rfl,?_⟩
    dsimp only
    rw [List.length_append,List.length_append]
    change 10 + (publish tag p (.add i :: m) tail).events.length + 1 = 11 + (publish tag p (.add i :: m) tail).events.length
    omega
  | lift s x p ih =>
    rw [publish,Script.emit,← ih]
    apply measure_eq
    refine ⟨rfl,?_⟩
    dsimp only
    rw [List.length_append,List.length_append]
    change 12 + (publish tag p (.climb s x :: m) tail).events.length + 1 = 13 + (publish tag p (.climb s x :: m) tail).events.length
    omega

end
end FastLDMI.TrailWorker

/-! Reverse the supplied bit stack and filter the emitted labels. No list append occurs in the worker. -/

namespace FastLDMI.TrailWorker
open LDMI Arms Arms.Dag Arms.TF Arms.TJ Arms.TJ.Cull Steps TrailSteps
open scoped FastLDMI.TrailSteps
noncomputable section

variable {I K : Type}

def rewind {A : Type} : List A → List A → Evaluation (List A)
  | [],tail => do dispatch; load tail
  | i::l,tail =>
    let a := load i
    let b := load l
    let c := load tail
    let z := prepend a.value c.value
    let r := rewind b.value z.value
    ⟨r.value,dispatch.events ++ a.events ++ b.events ++ c.events ++ z.events ++
      jump.events ++ r.events⟩
termination_by structural l _ => l

theorem rewind_eq {A : Type} (l tail : List A) :
    measure (rewind l tail) = Pay.rewind l tail := by
  induction l generalizing tail with
  | nil => rfl
  | cons i l ih =>
    rw [rewind,Pay.rewind,← ih]
    apply measure_eq
    refine ⟨rfl,?_⟩
    dsimp only
    rw [List.length_append]
    exact add_comm 8 _

def sift : List (Dag.Label I K) → List Bool → Evaluation (List (Dag.Label I K))
  | x::l,b::s =>
    let a := load x
    let p := load l
    let k := load b
    let q := load s
    let y := sift p.value q.value
    let z := prepend a.value y.value
    let w := choose k.value z.value y.value
    ⟨w.value,dispatch.events ++ dispatch.events ++ a.events ++ p.events ++ k.events ++
      q.events ++ jump.events ++ y.events ++ z.events ++ w.events⟩
  | _,_ => do dispatch; dispatch; save []
termination_by structural l _ => l

theorem sift_eq (l : List (Dag.Label I K)) (bs : List Bool) :
    measure (sift l bs) = Pay.sift l bs := by
  induction l generalizing bs with
  | nil => cases bs <;> rfl
  | cons x l ih =>
    cases bs with
    | nil => rfl
    | cons b s =>
      rw [sift,Pay.sift,← ih]
      apply measure_eq
      refine ⟨rfl,?_⟩
      dsimp only
      rw [List.length_append,List.length_append,List.length_append]
      change 9 + (sift l s).events.length + 2 + 1 = (sift l s).events.length + 12
      omega

def collect (P : Script I K) (tag : I × I) (bs : List Bool) :
    Evaluation (List (Dag.Label I K)) := do
  let p ← load P
  let u ← load tag
  jump
  let v ← publish u p [] []
  let b ← load bs
  jump
  let r ← rewind b []
  let h ← load v
  let k ← load r
  jump
  sift h k

theorem collect_eq (P : Script I K) (tag : I × I) (bs : List Bool) :
    measure (collect P tag bs) = Pay.collect P tag bs := by
  rw [Pay.collect,← publish_eq,← rewind_eq,← sift_eq]
  apply measure_eq
  refine ⟨rfl,?_⟩
  simp only [collect,bind_events,List.length_append,TrailSteps.load,jump,List.length_cons,
    List.length_nil,TrailSteps.measure]
  change _ = _ + 8
  omega

end
end FastLDMI.TrailWorker
