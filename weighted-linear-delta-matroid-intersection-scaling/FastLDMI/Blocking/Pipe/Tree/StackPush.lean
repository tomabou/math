import FastLDMI.Blocking.Pipe.Tree.Calendar

/-! Combining the forward fresh list with an existing reverse stack. -/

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

variable {f f₁ f₂ : Forecast N K} {y y₁ y₂ : Stack N K} {t₀ : Trial N K}
  {quota acc : ℕ} {items : List (Record N K)}

def pushAll (ll : List (Group N K)) : List (Group N K) → Result (List (Group N K))
  | [] => ⟨ll,readNode 0+produce 1⟩
  | X::rr =>
    let v := pushAll (ll++[X]) rr
    ⟨v.value,readNode 2+formNode 2+callWith 2+v.cost+produce 1⟩

theorem pushAll_eq (ll rr : List (Group N K)) :
    (pushAll ll rr).value = ll ++ rr ∧ (pushAll ll rr).cost ≤ 40*rr.length+10 := by
  induction rr generalizing ll with
  | nil => simp only [pushAll,List.append_nil,List.length_nil];exact ⟨trivial,by scalar_charges⟩
  | cons X rr ih =>
    obtain ⟨e,v⟩ := ih (ll++[X])
    simp only [pushAll,List.length_cons,e,List.append_assoc,List.singleton_append]
    exact ⟨trivial,by scalar_charges⟩

def proceed (quota acc size : ℕ) := acc = 0 ∨ (acc < quota ∧ size ≤ quota)

def inspectStack (a : ℕ) :=
  readNode a+fields 1+fields 2+arith1+3*test1+2*arith1+test1

def endWork (a : ℕ) := inspectStack a + produce 2

def growWork (ll rr : List (Group N K)) (t : ℕ) :=
  inspectStack 2+test1+fields 3+callWith 7+t+callWith 2+(pushAll ll rr).cost+
  arith1+produce 3+callWith 7+fields 2+formNode 2+formNode 2+produce 2

def askWork :=
  inspectStack 2+test1+fields 3+2*readNode 2+2*arith1+produce 3+
  callWith 7+fields 2+produce 4+formNode 1+formNode 2+formNode 2+formNode 2+produce 2

end
end FastLDMI.Blocking.Tree
