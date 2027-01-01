import FastLDMI.Blocking.Pipe.Tier.Predecessor

/-! Convert each board index to a lock flag, an arm index and a fee flag. Terminal coordinates always incur a fee. -/

namespace FastLDMI.Blocking.Tree.Tier
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section


open Sum Global.Finder Boarding
variable {K T I : Type} [Field K] [DecidableEq K] [Fintype T] [Fintype I]
  [DecidableEq T] [DecidableEq I] {N n i j k m w q C G p r : ℕ}
  {s : Slots (Axes T I)} {H D E U Z : Finset (Axes T I)}
  {B : Matrix (Axes T I) (Axes T I) K} {x y z : Axes T I}
  {S R : Finset T} {o : Board T (Axes T I) N} {u v : Fin N}
  {Q W F J L P : Finset (Fin N)}

namespace Tips

variable (ll : Axis (Axes T I))

variable (o : Board T (Axes T I) N) (s : Slots (Axes T I)) (H : Finset (Axes T I))

def classify (u : Fin N) :=
  let t := fields 4+5*arith1+2*test1+3*fetch1+2*formNode 1+3*readNode 1
  let v := fields 3+3*fetch1+test1+arith1
  match o.unpack u with
  | some (inr (inl i)) =>
    let m := findPred s i ll.indices
    let a := decide (Heavy s H i)
    let b := o.place (Track.endpt m.value)
    Result.mk (a,b,!a) (t+v+fetch1+callWith 3+m.cost+fetch1+3*arith1+arith1+produce 3)
  | some (inr (inr i)) =>
    let a := decide (Heavy s H i)
    ⟨(false,u,!a),t+v+arith1+2*pass1+produce 3⟩
  | _ => ⟨(false,u,true),t+3*pass1+produce 3⟩

def latch : Latch (Fin N) :=
  ⟨fun i => (classify ll o s H i).value.1,
   fun i => (classify ll o s H i).value.2.1,
   fun i => (classify ll o s H i).value.2.2⟩

def register :=
  let a := tabulate (Bound.given N) (classify ll o s H)
  let t : Latch (Fin N) := ⟨fun i => (a.value i).1,fun i => (a.value i).2.1,fun i => (a.value i).2.2⟩
  Result.mk t (fields 4+callWith 2+a.cost+produce 3)

theorem classify_time (u : Fin N) :
    (classify ll o s H u).cost ≤ 100*(ll.len+1) := by
  unfold classify
  split
  next i _ =>
    have h := findPred_cost s i ll.indices
    unfold Axis.len
    scalar_charges
  all_goals scalar_charges

theorem register_spec :
    (register ll o s H).value = latch ll o s H ∧
    (register ll o s H).cost ≤ 150*(N+1)*(ll.len+1) := by
  have t := MM.tabulate_spec (Bound.given N) _ (classify_time ll o s H)
  simp only [register,t.1]
  refine ⟨rfl,?_⟩
  have h := t.2
  simp only [MM.loopCost] at h
  simp only [callWith,fields,produce,pass1,sendArgs,returnArgs,fetch1,store1]
  ring_nf at h ⊢
  omega

end Tips

end
end FastLDMI.Blocking.Tree.Tier
