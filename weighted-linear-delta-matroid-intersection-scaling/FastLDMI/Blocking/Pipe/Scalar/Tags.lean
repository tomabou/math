import FastLDMI.Blocking.Pipe.Scalar.Decode

/-! Charging each variant at its own arity and sum depth. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

def viewCost (fields depth : ℕ) :=
  1 + 1 + fields + 2 * (fields-1) + 2 * depth

variable {P Q : Type} {w : Zone I X K} {f : P → Q}

def MatchOp.time (p : MatchOp w f) (x : P) : ℕ :=
  match p with
  | .face => match x with
    | .root _ => viewCost 1 1
    | .inner _ _ => viewCost 2 1
  | .trail => match x with
    | .stop => viewCost 0 1
    | .first _ _ _ _ => viewCost 4 2
    | .second _ _ _ _ _ => viewCost 5 2
  | .hook => match x with
    | .stop => viewCost 0 1
    | .tie _ _ _ => viewCost 3 2
    | .resume _ _ _ _ => viewCost 4 2
  | .ctxt => match x with
    | .stop => viewCost 0 1
    | .root _ _ _ => viewCost 3 2
    | .left _ _ _ => viewCost 3 3
    | .right _ _ => viewCost 2 3
  | .fore => match x with
    | .idle _ _ => viewCost 2 1
    | .notify _ _ _ => viewCost 3 2
    | .root _ _ _ _ => viewCost 4 3
    | .look _ _ _ _ => viewCost 4 4
    | .back _ _ _ _ => viewCost 4 4
  | .chit => match x with
    | .item _ _ => viewCost 2 1
    | .leaf => viewCost 0 2
    | .fork _ => viewCost 1 2
  | .cur => match x with
    | .idle _ _ => viewCost 2 1
    | .start _ _ => viewCost 2 2
    | .read _ _ => viewCost 2 3
    | .branch _ _ _ => viewCost 3 4
    | .bottom _ _ => viewCost 2 5
    | .flat _ _ _ _ => viewCost 4 6
    | .walk _ _ _ _ _ _ _ => viewCost 7 7
    | .pop _ _ _ _ _ => viewCost 5 8
    | .swallow _ _ _ _ => viewCost 4 9
    | .confirm _ _ _ => viewCost 3 10
    | .back _ _ _ _ => viewCost 4 10

theorem MatchOp.limit (p : MatchOp w f) (x : P) : p.time x ≤ 40 := by
  cases p <;> cases x <;> simp only [MatchOp.time] <;> decide

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
