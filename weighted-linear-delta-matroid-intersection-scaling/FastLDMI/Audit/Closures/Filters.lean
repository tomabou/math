import FastLDMI.Audit.Closures.Axis
import FastLDMI.DTree.Subtype
import FastLDMI.Arms.Coordinates.Report
import FastLDMI.Blocking.Pipe.Tree.UnloadBoard
import FastLDMI.Blocking.Pipe.Tier.CircuitLayers
import FastLDMI.Execution.Steps.Micro

/-! # Finite support and subtype observations

A list of subtype addresses has the same data as the selection result.
The next two finite-set results are observations of the actual mask
arrays. The set difference at replay time invokes a scalar mask program.
-/
namespace FastLDMI.Audit.Closures
open LDMI MM Blocking
open Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Control Arms.Dag
noncomputable section

theorem selected {V : Type} (v : DTree.Index V) (p : V → Prop)
    (f : V → Result Bool) (h : ∀ i, (f i).value = true ↔ p i) :
    let a := Emit.Seq.select f v.list
    let b := v.filter p f h
    b.value.list.map Subtype.val = a.value ∧ b.cost = a.cost + 4 := by
  refine ⟨?_,rfl⟩
  simp only [DTree.Index.filter]
  exact (List.attachWith_map_val (f:=id) _).trans (List.map_id _)

theorem mask_cells (n : ℕ) (g : Fin n → Measured Bool) :
    let a := Arms.Coordinates.table n g
    let b := Arms.Coordinates.mask n g
    (∀ i, (i ∈ b.result ↔ a.result i = true)) ∧ b.time = a.time + 4 :=
  ⟨fun i => by simp [Arms.Coordinates.mask],rfl⟩

open Sum

variable {T I : Type} [DecidableEq T] [DecidableEq I] {N : ℕ}

def decode (o : Tree.Boarding.Board T I N) (t : Axis T) (l : Axis I) (F : Finset (Fin N))
    (u : T → Bool) (v : I → Bool) :=
  let a := Emit.Fresh.over t.indices (fun i =>
    Result.mk (decide (o.place (inl i) ∈ F)) (fields 2+fetch1+2*arith1+fetch1+produce 1)) u
  let b := Emit.Fresh.over l.indices (fun i =>
    Result.mk (decide (o.place (inr (inl i)) ∈ F)) (fields 2+fetch1+arith1+fetch1+produce 1)) v
  Result.mk (a.value,b.value) (callWith 3+a.cost+callWith 3+b.cost+produce 2)

theorem decode_ok [Fintype T] [Fintype I] (o : Tree.Boarding.Board T I N)
    (t : Axis T) (l : Axis I) (F : Finset (Fin N)) (u : T → Bool) (v : I → Bool) :
    let a := decode o t l F u v
    let b := o.unload t l F
    (∀ i, i ∈ b.value.1 ↔ a.value.1 i = true) ∧
    (∀ j, j ∈ b.value.2 ↔ a.value.2 j = true) ∧ b.cost = a.cost := by
  simp only [decode,Emit.Fresh.static_axis t _ u false,Emit.Fresh.static_axis l _ v false,
    Tree.Boarding.Board.unload,Finset.mem_filter,Finset.mem_univ,true_and,
    iff_self,implies_true]

open Lite
omit [DecidableEq I] in
theorem reduced_ok {X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] (w : Zone I X K) (L H : Finset I) :
    let r := Wire.reduced w L H
    (Steps.runMicro (omitCode K w.dia) (L,H)).Emits r.value r.cost :=
  Steps.micro_exact (omitCode K w.dia) (L,H)

end
end FastLDMI.Audit.Closures
