import FastLDMI.Blocking.Pipe.Tier.CircuitStage

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
set_option synthInstance.maxSize 1800

variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V W : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ χ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v l r : ℕ}


variable [Fintype I] [Fintype X] {w : Zone I X K}
    {α : Panel I} {q : Room w.plan.slot} {p : Pad I} {R : Frame I}

namespace Boot

/-- Five parallel arrays. The row entry is an immutable handle to a
delayed matrix row, or the shared zero row. The last entry is a tagged
pointer. No vector coefficients or expanded fibers are copied. -/
structure Cell (I X K : Type) where
  used : Bool
  listed : Bool
  key : X
  row : I → K
  mark : Pointer I

def blank (a : X) : Cell I X K := ⟨false,false,a,0,.ref 0⟩

def filled (w : Zone I X K) (i : I) : Cell I X K :=
  ⟨decide (i ∈ w.T),decide (i ∈ w.T ∧ i ∉ w.H),
    w.plan.ord (w.plan.base i),w.matrix i,initial w.T w.plan.base i⟩

/-- Clear every slot, writing the identity key, two zero flags, a handle
to the zero row, and the pointer to gate zero. -/
def clear : List X → Result (X → Cell I X K)
  | [] => ⟨blank,test1+storeFields 5+produce 1⟩
  | a::xs =>
    let z := clear xs
    ⟨Function.update z.value a (blank a),readNode 2+callWith 1+z.cost+
      fields 5+formNode 1+storeFields 5+produce 1⟩

/-- Read the row address, the base and its address. Both tests of
membership in T read the live and source bits separately. The pointer
test also checks whether the base is fixed. -/
def install (w : Zone I X K) (z : X → Cell I X K) : List I → Result (X → Cell I X K)
  | [] => ⟨z,test1+produce 1⟩
  | i::xs =>
    let t := install w z xs
    let addr := fields 4 + 4*fetch1
    let flags := fields 3 + 5*fetch1 + 6*arith1
    let pin := arith1 + arith1 + test1 + formNode 1
    ⟨Function.update t.value (w.plan.ord i) (filled w i),
      readNode 2+callWith 3+t.cost+addr+flags+pin+
        fetch1+fields 5+storeFields 5+produce 1⟩

def arrays (w : Zone I X K) :=
  let z := clear (I:=I) (K:=K) w.dex.indices
  let t := install w z.value w.dia.indices
  Result.mk t.value (fields 2+callWith 1+z.cost+callWith 3+t.cost+produce 1)

theorem clear_cost (xs : List X) :
    (clear (I:=I) (K:=K) xs).cost ≤ xs.length*40+10 := by
  induction xs with
  | nil => simp only [clear];scalar_charges
  | cons a xs ih => simp only [clear,List.length_cons];scalar_charges

theorem install_cost (w : Zone I X K) (z : X → Cell I X K) (xs : List I) :
    (install w z xs).cost ≤ xs.length*80+10 := by
  induction xs with
  | nil => simp only [install];scalar_charges
  | cons i xs ih => simp only [install,List.length_cons];scalar_charges

theorem arrays_cost (w : Zone I X K) :
    (arrays w).cost ≤ 100*(1+w.dia.len+w.dex.len) := by
  have c := clear_cost (I:=I) (K:=K) w.dex.indices
  have e := install_cost w (clear w.dex.indices).value w.dia.indices
  simp only [arrays,Axis.len]
  scalar_charges

end Boot

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
