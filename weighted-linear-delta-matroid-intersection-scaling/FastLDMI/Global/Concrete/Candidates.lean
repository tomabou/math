import FastLDMI.Global.Concrete.Scan

/-! # A candidate scan can use a lazy linear combination of two rows -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
namespace Supplied
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I]

/-- The pivot operation retains a scalar coefficient and the two
original row handles. The direct case retains just its one handle. -/
inductive RowView (I K : Type)
  | single (x : I → K)
  | difference (x y : I → K) (c : K)

def readAt : RowView I K → I → Result K
  | .single x,i =>
    ⟨x i,directRow+2*directRow+3*test1+3*arith1⟩
  | .difference x y c,i =>
    let a := x i
    let b := y i
    ⟨a-c*b,directRow+directRow+directRow+3*test1+arith1+arith1+arith1⟩

/-- Both encodings use the same padded cell instruction. -/
def row : RowView I K → I → K
  | .single x => x
  | .difference x y c => x - c • y

omit [LinearOrder I] [Fintype I] [DecidableEq K] in
theorem readAt_eq (v : RowView I K) (i : I) :
    readAt v i = ⟨row v i,cellCharge⟩ := by
  cases v <;> rfl

def either (x y : RowView I K) (i : I) : Result Bool :=
  let a := readAt x i
  let b := readAt y i
  ⟨decide (a.value ≠ 0 ∨ b.value ≠ 0),a.cost+b.cost+test1+test1+test1⟩

def pair (o : Arms.Dag.Order I) (H : Finset I) (x y : RowView I K) :=
  search (either x y) (entries o H)

theorem pair_eq (o : Arms.Dag.Order I) (H : Finset I) (x y : RowView I K) :
    pair o H x y = lastPair o H (row x) (row y) := by
  apply search_at
  intro i _
  rw [either,readAt_eq,readAt_eq]
  rfl

def separated (δ : Deck I X) (m : Memo X I K) (x : RowView I K) (i : I) : Result Bool :=
  let a := readAt x i
  let b := δ.ord i
  let j := m.key b
  let t := m.key δ.anchor
  ⟨decide (a.value ≠ 0 ∧ j ≠ t),
    a.cost+test1+test1+test1+directKey+directKey+fetch1+fetch1+fetch1⟩

theorem seek_eq (δ : Deck I X) (m : Memo X I K) (x : RowView I K) :
    search (separated δ m x) (entries δ.row δ.H) = seek δ m (row x) := by
  apply search_at
  intro i _
  rw [separated,readAt_eq]
  rfl

end Supplied

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
