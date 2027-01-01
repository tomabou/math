import FastLDMI.Blocking.Pipe.Tree.ProbeSpec

/-! One probe per group partitions the stack into idle groups and requested arm recoveries. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
  {θ : MM.Kernels} {u v : Fin N} {A B : Sq K N} {S P T R U H : Finset (Fin N)}

variable {X Y : Group N K} {stack list₀ : List (Group N K)}
  {g : Fin N → Fin N} {z₀ z₁ : Physical N K} {p₀ : Fin N → K} {F : TF.Book (Fin N) K n}
  {axis : Axis (Fin N)}

open Group

variable {lo hi p r₀ : ℕ} {D E : List (Zone N K)} {ll rr : List (Group N K)}
  {W : Zone N K} {z₂ : Physical N K}

structure RequestArm (N : ℕ) (K : Type) where
  key : Fin N
  group : Group N K

def request (P : Finset (Fin N)) (X : Group N K) :=
  (X.probe P).value.map (fun i => RequestArm.mk i X)

def idle (P : Finset (Fin N)) (ll : List (Group N K)) :=
  ll.filter fun X => (X.probe P).value.isNone

def demands (P : Finset (Fin N)) (ll : List (Group N K)) :=
  ll.reverse.filterMap (request P)

/-- Both projections are read newest-first. -/
def divide (P : Finset (Fin N)) : List (Group N K) →
    Result (List (Group N K) × List (RequestArm N K))
  | [] => ⟨([],[]),readNode 0+2*formNode 0+produce 2⟩
  | X::xs =>
    let y := divide P xs
    let j := X.probe P
    let cost := readNode 2+callWith 2+y.cost+fields 2+callWith 2+j.cost
    match j.value with
    | none => ⟨(X::y.value.1,y.value.2),cost+readNode 0+formNode 2+produce 2⟩
    | some i =>
      ⟨(y.value.1,RequestArm.mk i X :: y.value.2),cost+readNode 1+produce 2+formNode 2+produce 2⟩

theorem divide_value (P : Finset (Fin N)) (ll : List (Group N K)) :
    (divide P ll).value =
      (ll.filter (fun X => (X.probe P).value.isNone),ll.filterMap (request P)) := by
  induction ll with
  | nil => rfl
  | cons X l ih =>
    cases e : (X.probe P).value <;>
      simp [divide,List.filterMap_cons,request,e,ih]

theorem roster_value (P : Finset (Fin N)) (ll : List (Group N K)) :
    (divide P ll.reverse).value = ((idle P ll).reverse,demands P ll) := by
  rw [divide_value,idle,demands,List.filter_reverse]

end
end FastLDMI.Blocking.Tree
