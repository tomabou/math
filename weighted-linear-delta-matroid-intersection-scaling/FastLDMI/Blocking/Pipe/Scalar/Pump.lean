import FastLDMI.Blocking.Pipe.Scalar.Requests

/-! Run one producer until its local allowance is exhausted or an argument is missing. The caller takes ownership of the returned lists. Queues grow by cons on return, so there is no list append in the implementation. -/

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

structure Delivery (I D P Q R : Type) where
  cache : Finset I
  state : R
  rest : List P
  sent : List Q
  hard : Bool
  request : Request I D

namespace Delivery

def stop (C : Finset I) (s : R) (xs : List P) (hard : Bool) : Delivery I D P Q R :=
  ⟨C,s,xs,[],hard,.empty⟩

def post (d : Delivery I D P Q R) (h : Receipt I K D Q)
    (C : Finset I) (e : Pulse I Q) : Delivery I D P Q R :=
  {d with sent := optPush e.message d.sent,request := d.request.insert h C e}

end Delivery

namespace Control
/-- Stop test, two empty list handles, the pair of request lists and the return record. -/
def haltTime := test1 + pass1 + pass1 + pair2 + returnArgs 7
/-- Call one polling entry and inspect its result tag. -/
def askTime := test1 + sendArgs 1 + fetch1 + test1
def waitingTime := test1 + pass1 + pass1 + pair2 + returnArgs 7
def takeTime := test1 + fetch1 + fetch1 + pair2 + sendArgs 2 + arith1 + sendArgs 4 + pass1
def giveTime := fetch1 + fetch1 + arith1 + sendArgs 4 + fetch1 + fetch1 + fetch1 +
    pair2 + returnArgs 7
end Control

def pump (code : Controller w p) (recpt : Receipt I K D Q) (L : ℕ) :
    ℕ → Finset I → R → List P → MM.Result (Delivery I D P Q R)
  | 0,C,s,xs => ⟨.stop C s xs true,haltTime⟩
  | n+1,C,s,xs =>
    let a := code.look s
    let t := askTime + a.cost
    match a.value with
    | none =>
      match xs with
      | [] => ⟨.stop C s [] false,t+waitingTime⟩
      | x::ys =>
        let b := code.read s x
        let u := pump code recpt L n C b.value ys
        ⟨u.value,t+takeTime+b.cost+u.cost⟩
    | some (e,y) =>
      let c := checkout L C e
      let u := pump code recpt L (n+1-c) (register C e.column) y xs
      ⟨u.value.post recpt C e,t + giveTime + checkTime C e + recpt.time e +
        messageTime e.message + u.cost⟩
termination_by n _ _ _ => n
decreasing_by
  · omega
  · have := checkout_pos L C e
    omega

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
