import FastLDMI.Blocking.Pipe.Scalar.MaskCheck

/-! The inward sweep pays for every accepted reservation even if a later one supersedes it. -/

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

def words : Plan I K → ℕ
  | .base _ _ => 1
  | .add _ q => 1 + words q
  | .put _ _ _ q => 1 + words q

def inward (o : Arms.Dag.Order I) (T : Finset I) (φ : I → I) :
    Plan I K → Result (I → I)
  | .base _ _ => ⟨φ,readNode 2+produce 1⟩
  | .add _ q =>
    let u := inward o T φ q
    ⟨u.value,readNode 2+callWith 4+u.cost+produce 1⟩
  | .put U _ _ q =>
    let u := inward o T φ q
    let m := merge K o T u.value U
    ⟨m.value,readNode 4+callWith 4+u.cost+callWith 4+m.cost+produce 1⟩

theorem inward_value (q : Plan I K) : (inward o T φ q).value = Pipe.finish T q φ := by
  induction q with
  | base => rfl
  | add _ _ ih => exact ih
  | put _ _ _ _ ih => simp only [inward,merge_value,Pipe.finish,ih,over]

theorem inward_cost (o : Arms.Dag.Order I) (T : Finset I) (φ : I → I)
    (q : Plan I K) : (inward o T φ q).cost ≤ 600*(o.axis.len+1)*words q := by
  induction q with
  | base => simp only [words,inward];scalar_charges
  | add i q ih => simp only [words,inward,Nat.mul_add _ 1,Nat.mul_one];scalar_charges
  | put U H x q ih =>
    have h := merge_time K (o:=o) (T:=T) (φ:=(inward o T φ q).value) (U:=U)
    simp only [words,inward,Nat.mul_add _ 1,Nat.mul_one]
    scalar_charges

end RestorePlan

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
