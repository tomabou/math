import FastLDMI.Blocking.Pipe.Tier.HandleConclude

/-! Tagged row addresses occupy one handle per slot. Both startup passes and the directory creation use the same field counts as the original arrays. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
set_option synthInstance.maxSize 1800

variable {I X K U D : Type} [LinearOrder I] [LinearOrder X]
    {d : Arms.Dag.Order X} {q : Room d} {L H T : Finset I}
    {i j : I} {a b c : X} {n m : ℕ}
    {R S Y Z : Type} {x : I → U} {A : I → I → U}

variable [Fintype I] [Fintype X] [Field K] [DecidableEq K]
open Boot
namespace Tagged

structure Rows (I U : Type) where
  zero : I → U
  matrix : I → I → U

def blank (t : Rows I U) (a : X) : Cell I X U := ⟨false,false,a,t.zero,.ref 0⟩

def filled (t : Rows I U) (w : Zone I X K) (i : I) : Cell I X U :=
  ⟨decide (i ∈ w.T),decide (i ∈ w.T ∧ i ∉ w.H),
    w.plan.ord (w.plan.base i),t.matrix i,initial w.T w.plan.base i⟩

def clear (t : Rows I U) : List X → Result (X → Cell I X U)
  | [] => ⟨blank t,test1+storeFields 5+produce 1⟩
  | a::xs =>
    let z := clear t xs
    ⟨Function.update z.value a (blank t a),readNode 2+callWith 1+z.cost+
      fields 5+formNode 1+storeFields 5+produce 1⟩

def install (r : Rows I U) (w : Zone I X K) (z : X → Cell I X U) : List I → Result (X → Cell I X U)
  | [] => ⟨z,test1+produce 1⟩
  | i::xs =>
    let t := install r w z xs
    let addr := fields 4 + 4*fetch1
    let flags := fields 3 + 5*fetch1 + 6*arith1
    let pin := arith1 + arith1 + test1 + formNode 1
    ⟨Function.update t.value (w.plan.ord i) (filled r w i),
      readNode 2+callWith 3+t.cost+addr+flags+pin+
        fetch1+fields 5+storeFields 5+produce 1⟩

def arrays (r : Rows I U) (w : Zone I X K) :=
  let z := clear r w.dex.indices
  let t := install r w z.value w.dia.indices
  Result.mk t.value (fields 2+callWith 1+z.cost+callWith 3+t.cost+produce 1)

def boot (r : Rows I U) (w : Zone I X K) (q : Room w.plan.slot) (α : Panel I) :
    Result (Stage q I U) :=
  let z := arrays r w
  let r := Registry.create q (Boot.keys z.value) (Boot.listed z.value)
  ⟨⟨⟨α.pad,r.value,Boot.used z.value,Boot.rows z.value,Boot.marks z.value⟩,α.refs⟩,
   callWith 1+z.cost+fields 5+callWith 3+r.cost+fields 2+formNode 5+formNode 2+produce 1⟩


end Tagged

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire

