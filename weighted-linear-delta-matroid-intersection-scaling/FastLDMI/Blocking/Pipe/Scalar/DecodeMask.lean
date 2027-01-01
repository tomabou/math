import FastLDMI.Blocking.Pipe.Scalar.FinalColors

/-! The outward sweep. A path is read only when all its candidate slots are unclaimed. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

variable [Fintype I] [Fintype X]
    {P Q R J B₁ B₂ : Type} {m n t u : ℕ}
    {f : P → Q} {g : P → R} {h : P → J}


open MM (Result)

open Control
namespace RestorePlan
variable {δ : ℕ} {ρ : I → K} {aPlan : Plan I K} {M P₀ P₁ : Finset I}

def takeRow (i : I) (M U : Finset I) : Result (Finset I) :=
  if i ∈ M then ⟨U,fetch1+test1+produce 1⟩
  else ⟨insert i U,fetch1+test1+store1+produce 1⟩

theorem takeRow_value (i : I) : (takeRow i M U).value = U ∪ ({i} \ M) := by
  by_cases k : i ∈ M <;> ext j <;> simp [takeRow,k] <;> grind

theorem takeRow_time (i : I) (M U : Finset I) : (takeRow i M U).cost ≤ 6 := by
  unfold takeRow
  split <;> scalar_charges

def outward (o : Arms.Dag.Order I) (δ : ℕ) (A : I → I → K) (T : Finset I) (ψ : I → I) :
    Plan I K → Finset I → Result (Finset I)
  | .base i j,M =>
    let z := invoke (clearCode K o.axis) ()
    let u := takeRow i M z.value
    let v := takeRow j M u.value
    ⟨v.value,readNode 2+callWith 1+z.cost+2*callWith 3+u.cost+v.cost+produce 1⟩
  | .add i q,M =>
    let u := outward o δ A T ψ q M
    let v := takeRow i M u.value
    ⟨v.value,readNode 2+callWith 7+u.cost+callWith 3+v.cost+produce 1⟩
  | .put U H x q,M =>
    let u := collect K o T ψ U
    let z := contained u.value M o.axis.indices
    let m := readNode 4+callWith 4+u.cost+callWith 3+z.cost+test1
    if z.value then
      let v := outward o δ A T ψ q M
      ⟨v.value,m+callWith 7+v.cost+produce 1⟩
    else
      let l := invoke (overlapCode K o.axis) (u.value,H)
      let r := pathRun o δ A l.value x
      let w := invoke (sharedCode K o.axis) (M,u.value)
      let v := outward o δ A T ψ q w.value
      let y := invoke (sharedCode K o.axis) (v.value,r.value)
      ⟨y.value,m+3*callWith 2+l.cost+callWith 5+r.cost+w.cost+callWith 7+v.cost+y.cost+produce 1⟩

theorem takeRow_pair (i j : I) :
    (takeRow j M (takeRow i M ∅).value).value = {i,j} \ M := by
  rw [takeRow_value,takeRow_value]
  ext k
  simp only [mem_union,mem_sdiff,mem_singleton,mem_insert,notMem_empty]
  tauto

end RestorePlan

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
