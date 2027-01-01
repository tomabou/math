import FastLDMI.Blocking.Pipe.Tier.LiteBlend

/-! A peak scan visits only the addresses of its slab. The predicate is evaluated as each address is read. No auxiliary global bitmap is built. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
variable {I X Y K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v : ℕ}

variable [Fintype I] {T₀ : Finset I}
variable {width depth : ℕ}

def scanCost (n t : ℕ) := callWith 3 + produce 1 + test1 +
  n*(readNode 2+test1+t+test1+test1+2*fetch1+test1+produce 1+pass1)

def inspectAt (o : Arms.Dag.Order I) (H : Finset I) (f : I → Bool) (t : ℕ) :
    Result (Option I) :=
  ⟨selectTop (H.filter (fun i => f i)) (entries o H),scanCost (entries o H).length t⟩

theorem inspectAt_ok (o : Arms.Dag.Order I) (H : Finset I) (f : I → Bool) (t : ℕ) :
    (inspectAt o H f t).value = o.peak (H.filter (fun i => f i)) := by
  apply selectTop_eq
  exact fun i m => ⟨i,entries_mem.mpr (mem_filter.mp m).1,m,le_rfl⟩

theorem inspectAt_cost (o : Arms.Dag.Order I) (H : Finset I) (f : I → Bool) (t : ℕ) :
    (inspectAt o H f t).cost ≤ 16 + H.card*(t+16) := by
  simp only [inspectAt,entries_length,scanCost]
  simp only [fields,readNode,fetch1,produce,store1,returnArgs,pass1,test1,callWith,sendArgs]
  ring_nf
  omega

def directRow := 6*fetch1+2*test1
def directKey := 3*fetch1+test1
def cellCharge := 3*directRow+3*test1+3*arith1

def lastPair (o : Arms.Dag.Order I) (H : Finset I) (x y : I → K) :=
  inspectAt o H (fun i => decide (x i ≠ 0 ∨ y i ≠ 0)) (2*cellCharge+3*test1)

theorem lastPair_ok (o : Arms.Dag.Order I) (H : Finset I) (x y : I → K) :
    (lastPair o H x y).value = o.last H (Route.offer x) (Route.offer y) := by
  simp [lastPair,inspectAt_ok,Order.last,Kernel.mark,Route.offer]

theorem lastPair_cost (o : Arms.Dag.Order I) (H : Finset I) (x y : I → K) :
    (lastPair o H x y).cost ≤ 100*(H.card+1) := by
  refine (inspectAt_cost ..).trans ?_
  unfold cellCharge directRow
  scalar_charges

def seek (δ : Deck I X) (m : Memo X I K) (x : I → K) :=
  inspectAt δ.row δ.H (fun i =>
    decide (x i ≠ 0 ∧ m.key (δ.ord i) ≠ m.key δ.anchor))
    (cellCharge+3*test1+2*directKey+3*fetch1)

theorem seek_ok (δ : Deck I X) (m : Memo X I K) (x : I → K) :
    (seek δ m x).value = δ.scan m x := by
  simp [seek,inspectAt_ok,Deck.scan,Deck.missing]

theorem seek_cost (δ : Deck I X) (m : Memo X I K) (x : I → K) :
    (seek δ m x).cost ≤ 100*(δ.H.card+1) := by
  refine (inspectAt_cost ..).trans ?_
  unfold cellCharge directRow directKey
  scalar_charges

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

