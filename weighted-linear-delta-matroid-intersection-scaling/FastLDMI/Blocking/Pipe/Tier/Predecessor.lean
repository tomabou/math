import FastLDMI.Blocking.Pipe.Tier.Ordered

/-! Find the preceding arm by scalar identifier and height tests over the list of input slots. -/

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

variable (ll : Axis (Axes T I)) (s : Slots (Axes T I)) (x : Axes T I)

def findPred : List (Axes T I) → Result (Axes T I)
  | [] => ⟨x,readNode 0+pass1+produce 1⟩
  | y::ys =>
    let r := findPred ys
    let h := s.track.follows x y
    let t := fields 3+6*fetch1+4*test1+3*arith1+test1
    ⟨if h then y else r.value,readNode 2+callWith 3+r.cost+t+test1+pass1+produce 1⟩

theorem findPred_ok (ys : List (Axes T I)) (p : ∃ y ∈ ys, s.track.follows x y) :
    s.track.follows x (findPred s x ys).value := by
  induction ys with
  | nil => simp at p
  | cons z ys ih =>
    simp only [findPred]
    split
    next t => exact t
    next t =>
      apply ih
      obtain ⟨y,m,w⟩ := p
      exact ⟨y,(List.mem_cons.mp m).resolve_left (fun k => t (k ▸ w)),w⟩

theorem findPred_cost (ys : List (Axes T I)) :
    (findPred s x ys).cost ≤ 40*ys.length+5 := by
  induction ys with
  | nil => simp only [findPred,List.length_nil];scalar_charges
  | cons y ys ih => simp only [findPred,List.length_cons];scalar_charges

def prior := (findPred s x ll.indices).value

theorem follows (a : Compressed.Shape s H) (h : Heavy s H x) :
    s.track.follows x (prior ll s x) := by
  obtain ⟨y,b⟩ := predecessor a h
  exact findPred_ok _ _ _ ⟨y,ll.contains y,b⟩

end Tips

end
end FastLDMI.Blocking.Tree.Tier
