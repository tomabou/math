import FastLDMI.Blocking.Pipe.Scalar.FlatLog

/-! Masks for the two recursive calls at an ordinary pivot. The pivot row itself is only a reference in the returned reconstruction plan. -/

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
abbrev Choice (I X K : Type) := Memo X I K × Reply I K
abbrev Sides (I : Type) := Finset I × Finset I

def Choice.attach (a b : X) (z : Choice I X K) : Choice I X K :=
  match z.2 with
  | .loss W => (z.1.link a b W,z.2)
  | .win _ => z

def Choice.seal (T : Finset I) (ψ : I → I) (a b : X) (s : Sides I)
    (z : Choice I X K) : Choice I X K :=
  Choice.attach a b (z.1,cover T ψ s.1 s.2 z.2)

def Choice.path (b : X) (v : PathLog.Outcome I X K) : Choice I X K :=
  (v.1,response v.1 b v.2)

def insertFresh (v : Memo X I K) : Option (X × (I → K)) → Memo X I K
  | none => v
  | some (e,x) => v.add e x

def Choice.flat (b : X) (s : Sides I) (w : Option (X × (I → K)))
    (v : PathLog.Outcome I X K) : Choice I X K :=
  let r := response v.1 b v.2
  (v.1,if w.isSome then unmask s.2 r else r)

namespace ForkData

def load (f : ForkData I X K) (v : Memo X I K) : Memo X I K :=
  match f.loan with
  | none => v
  | some (e,_) => v.add e f.value

def first (f : ForkData I X K) (T : Finset I) (ψ : I → I) (s : Sides I) : Sides I :=
  let W := fiber T ψ f.k
  match f.kind with
  | .stay true => (W,s.2)
  | .stay false => (s.2,W)
  | _ => (∅,W)

def second (f : ForkData I X K) (s : Sides I) (W : Finset I) : Sides I :=
  match f.kind with
  | .top => (∅,W)
  | .stay _ => (s.1,W)
  | .mix => (s.2,W)

def unwind (f : ForkData I X K) (L : Finset I) (s : Sides I)
    (W : Finset I) (v : Choice I X K) : Choice I X K :=
  let r := revise L W f.value v.2
  let x := (v.1,match f.kind with
    | .top => r
    | _ => unmask s.2 r)
  match f.loan with
  | none => x
  | some (a,b) => Choice.attach a b x

def lift (f : ForkData I X K) (A : I → I → K) (T L : Finset I)
    (ψ : I → I) (v : Choice I X K) : Choice I X K :=
  match v.2 with
  | .loss _ => v
  | .win p => (v.1,.win (.add f.k (.put (fiber T ψ f.k) L (A f.k) p)))

end ForkData

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
