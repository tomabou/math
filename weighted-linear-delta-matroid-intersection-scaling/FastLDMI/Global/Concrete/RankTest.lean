import FastLDMI.Global.Concrete.Candidates
import FastLDMI.Blocking.Pipe.Tier.LiteProbe

/-! # Computing the ratio once and revisiting the same finite candidate list -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
namespace Supplied
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I]

def residue (x y : I → K) (k : I) : RowView I K :=
  let b := y k
  let c := x k
  if b = 0 then .single y else .difference x y (c/b)

omit [LinearOrder I] [Fintype I] in
theorem residue_eq (x y : I → K) (k : I) :
    row (residue x y k) = if y k = 0 then y else later y x k := by
  simp only [residue]
  split <;> rfl

def rank (o : Arms.Dag.Order I) (H : Finset I) (x y : I → K) : Result (Option I) :=
  let t := pair o H (.single x) (.single y)
  match t.value with
  | none => ⟨none,callWith 4+t.cost+test1+produce 1⟩
  | some k =>
    let v := residue x y k
    let u := pair o H v v
    ⟨if u.value.isSome then some k else none,
      callWith 4+t.cost+readNode 2+directRow+directRow+test1+arith1+callWith 4+u.cost+
      test1+produce 2⟩

theorem rank_eq (o : Arms.Dag.Order I) (H : Finset I) (x y : I → K) :
    rank o H x y = rankProbe o H x y := by
  simp only [rank,pair_eq,residue_eq]
  simp only [row,rankProbe,Nat.add_assoc,two_mul]
  cases (lastPair o H x y).value <;> rfl

def ratio (o : Arms.Dag.Order I) (H : Finset I) (x y : I → K) : Result K :=
  let v := pair o H (.single x) (.single x)
  let z := match v.value with
    | none => 0
    | some i => y i / x i
  ⟨z,callWith 4+v.cost+readNode 2+directRow+directRow+arith1+produce 1⟩

theorem ratio_eq (o : Arms.Dag.Order I) (H : Finset I) (x y : I → K) :
    ratio o H x y = quotient o H x y := by
  simp only [ratio,pair_eq,row,quotient,Nat.add_assoc,two_mul]
  cases (lastPair o H x x).value <;> rfl

end Supplied

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
