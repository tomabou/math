import FastLDMI.Blocking.Pipe.Scalar.ForkStep

/-! Unique reconstruction grammar for paired root questions and recursive lane visits. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {P Q R J B₁ B₂ : Type} {m n t u : ℕ}
    {f : P → Q} {g : P → R} {h : P → J}

variable {st st₀ st₁ st₂ : List (Stroke I X K)} {out₀ out₁ out₂ : List (Reply I K)}
    {p q : PathLog I X K} {mem : Memo X I K}
    {ord : I → X} {r r' : Reply I K} {π : Plan I K}
inductive DuelLog (I X K : Type)
  | same (a b : X)
  | proxy (a b u v i j : X) (d : PathLog I X K)
  | empty (a b : X)
  | flat (a b : X) (w : Option (X × (I → K))) (z : FlatLog I X K)
  | early (a b : X) (f : ForkData I X K) (d : DuelLog I X K)
  | again (a b : X) (f : ForkData I X K) (d n : DuelLog I X K)

namespace DuelLog

def strokes : DuelLog I X K → List (Stroke I X K)
  | .same a b => [.beginAt a b .same]
  | .proxy a b u v i j d => .beginAt a b (.proxy u v i j) :: d.strokes
  | .empty a b => [.beginAt a b .clear,.empty]
  | .flat a b w z => .beginAt a b .clear :: .wipe w :: z.strokes
  | .early a b f d => .beginAt a b .clear :: .split f :: d.strokes
  | .again a b f d n => .beginAt a b .clear :: .split f :: (d.strokes ++ n.strokes)

def answers : DuelLog I X K → List (Reply I K)
  | .same .. | .empty .. => []
  | .proxy _ _ _ _ _ _ d => d.answers
  | .flat _ _ _ z => z.answers
  | .early _ _ _ d => d.answers
  | .again _ _ _ d n => d.answers ++ n.answers

def won : DuelLog I X K → Bool
  | .same .. | .empty .. => false
  | .proxy _ _ _ _ _ _ d => d.won
  | .flat _ _ _ z => z.won
  | .early .. => true
  | .again _ _ _ _ n => n.won

def valid : DuelLog I X K → Prop
  | .same .. | .empty .. => True
  | .proxy _ _ _ _ _ _ d => d.valid
  | .flat _ _ _ z => z.valid
  | .early _ _ _ d => d.valid ∧ d.won = true
  | .again _ _ _ d n => d.valid ∧ d.won = false ∧ n.valid

def eval (A : I → I → K) (T L : Finset I) (ord : I → X) (ψ : I → I) :
    DuelLog I X K → Memo X I K → Sides I → Choice I X K
  | .same a b,m,s => Choice.seal T ψ a b s (m,.loss (m.hold b))
  | .proxy a b u v i j d,m,s =>
    Choice.seal T ψ a b s (Choice.path b (d.relay L ord u v i j m))
  | .empty a b,m,s => Choice.seal T ψ a b s (m,.loss s.2)
  | .flat a b w z,m,s =>
    Choice.seal T ψ a b s (Choice.flat b s w (z.eval L ord (insertFresh m w)))
  | .early a b f d,m,s =>
    let t := d.eval A T L ord ψ (f.load m) (f.first T ψ s)
    Choice.seal T ψ a b s (f.lift A T L ψ t)
  | .again a b f d n,m,s =>
    let t := d.eval A T L ord ψ (f.load m) (f.first T ψ s)
    let W := match t.2 with
      | .loss W => W
      | .win _ => ∅
    let u := n.eval A T L ord ψ t.1 (f.second s W)
    Choice.seal T ψ a b s (f.unwind L s W u)

end DuelLog

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
