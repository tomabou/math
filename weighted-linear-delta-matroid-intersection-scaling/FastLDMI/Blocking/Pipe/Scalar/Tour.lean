import FastLDMI.Blocking.Pipe.Scalar.Log

/-! Checkpoint scheduler on a compiled finite stack. The safety counter is consumed once per nested or repeated call. The schedule theorem will bound it before the run. -/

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

variable {P₀ P₁ Q₀ Q₁ R₀ R₁ D : Type}
    {f₀ : P → P} {g₀ : Q → Q} {r₀ : R → J → Prop}
    {p : Driver I P Q R} {q : Driver I P Q J}
    {s : R} {y₀ : J} {xs us : List P} {ys zs : List Q}
    {win : Bool} {bill : Spool.Bill I}
    {a₀ a₁ : Assembly I P} {b₀ b₁ : Assembly I Q}

variable {μ : List X} {h₀ h₁ : Assembly I (Mail X I K)}
    {hs : List (Finset I)} {cap L₀ W : ℕ} {link : Memo.Link X I K}
    {v : Tower I Q J} {τ : Tower I P R}
    {F₀ F₁ : Finset I}

variable {cache cache' : Finset I} {r : R} {v₀ : Q} {d₀ : P}
    {e₀ : Pulse I Q} {code : Controller w p} {recpt : Receipt I K D Q}
    {hard : Bool} {a b c₀ cost fuel n₀ : ℕ}

open Control

structure ArrivalLog (I D R : Type) where
  state : R
  cache : Finset I
  answer : Bool
  ledger : Ledger I D

namespace Control

def destination := test1 + test1 + returnArgs 5
def spent := test1 + test1 + returnArgs 5
/-- Inspect the layer and guard. Load the two state fields and issue the
producer call with its arguments. Then pass its queue and cache handles
to the next stage. On return inspect its outcome and the producer status. -/
def drain := test1 + test1 + arith1 + 2*fetch1 + sendArgs 4 +
  2*fetch1 + sendArgs 4 + 2*fetch1 + test1 + test1

def finishHere := 4*fetch1 + pair2 + pass1 + 4*store1 + returnArgs 5
def resumeHere := 4*fetch1 + pair2 + sendArgs 4 + 4*fetch1 + 4*store1 + returnArgs 5

end Control

def atEnd (s : R) (xs : List Unit) (C : Finset I) : MM.Result (ArrivalLog I D R) :=
  ⟨⟨s,C,!xs.isEmpty,.done⟩,destination⟩

def atLimit (s : R) (C : Finset I) : MM.Result (ArrivalLog I D R) :=
  ⟨⟨s,C,false,.done⟩,spent⟩

def absorb (d : MM.Result (Delivery I D P Q R)) (x : MM.Result (ArrivalLog I D J)) :
    MM.Result (ArrivalLog I D (R × J)) :=
  ⟨⟨(d.value.state,x.value.state),x.value.cache,x.value.answer,
      .send d.value.request x.value.ledger .done⟩,
    drain+d.cost+x.cost+finishHere⟩

def rerun (d : MM.Result (Delivery I D P Q R)) (x : MM.Result (ArrivalLog I D J))
    (y : MM.Result (ArrivalLog I D (R × J))) : MM.Result (ArrivalLog I D (R × J)) :=
  ⟨{y.value with ledger := .send d.value.request x.value.ledger y.value.ledger},
    drain+d.cost+x.cost+resumeHere+y.cost⟩

def tour (L cap : ℕ) : ℕ → {P R : Type} → {τ : Tower I P R} →
    Script X K D W τ → R → List P → Finset I → MM.Result (ArrivalLog I D R)
  | _,_,_,_,.finish,s,xs,C => atEnd s xs C
  | 0,_,_,_,.layer _ _ _ _,s,_,C => atLimit s C
  | fuel+1,_,_,_,.layer g label k child,s,xs,C =>
    let a := pump k label L cap C s.1 xs
    let b := tour L cap fuel child s.2 a.value.sent a.value.cache
    if b.value.answer || !a.value.hard then absorb a b
    else
      let c := tour L cap fuel (.layer g label k child)
        (a.value.state,b.value.state) a.value.rest b.value.cache
      rerun a b c
termination_by structural fuel _ _ _ _ _ _ _ => fuel

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
