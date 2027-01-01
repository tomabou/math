import FastLDMI.Blocking.Pipe.Scalar.Register

/-! Each dispatch has two lists, new ordinary columns and requested terminal pairs. A terminal mark is turned into a list entry by reading its scalar token. -/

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

structure Request (I D : Type) where
  columns : List I
  pairs : List D

def Receipt.issue {Q} (h : Receipt I K D Q) (e : Pulse I Q) : Option D :=
  match h with
  | .ordinary => none
  | .pair => if e.whole then e.message.map Bid.token else none

def Receipt.time {Q} (h : Receipt I K D Q) (e : Pulse I Q) : ℕ :=
  match h with
  | .ordinary => pass1
  | .pair => fetch1 + test1 + if e.whole then fetch1 + test1 +
      (if e.message.isSome then fetch1 + fetch1 + push1 else pass1) else pass1

theorem Receipt.limit (h : Receipt I K D Q) (e : Pulse I Q) : h.time e ≤ 10 := by
  cases h with
  | ordinary => exact (by decide : pass1 ≤ 10)
  | pair => simp only [Receipt.time];split_ifs <;> decide

theorem Receipt.count (h : Receipt I K D Q) (e : Pulse I Q) :
    (h.issue e).toList.length ≤ e.bill.full := by
  cases h with
  | ordinary => exact Nat.zero_le _
  | pair => rcases e with ⟨m,c,b⟩;cases b <;> cases m <;> simp [Receipt.issue,Pulse.bill]

def optPush (v : Option Q) (vs : List Q) :=
  match v with
  | none => vs
  | some x => x::vs

theorem optPush_eq (v : Option Q) (vs : List Q) : optPush v vs = v.toList ++ vs := by
  cases v <;> rfl

def Request.empty : Request I D := ⟨[],[]⟩
def Request.insert (q : Request I D) (h : Receipt I K D Q) (C : Finset I)
    (e : Pulse I Q) : Request I D :=
  ⟨optPush (unseen C e.column) q.columns,optPush (h.issue e) q.pairs⟩

def Request.size (q : Request I D) := q.columns.length + q.pairs.length

@[simp] theorem Request.empty_size : (empty : Request I D).size = 0 := rfl

theorem Request.insert_size (q : Request I D) (h : Receipt I K D Q) (C : Finset I)
    (e : Pulse I Q) :
    (q.insert h C e).size ≤ e.bill.full + (e.bill.columns \ C).card + q.size := by
  simp only [size,insert,optPush_eq,List.length_append,unseen_count]
  have := h.count e
  omega

def messageTime (v : Option Q) : ℕ :=
  fetch1 + test1 + (if v.isSome then fetch1 + push1 else pass1)

theorem messageTime_bound (v : Option Q) : messageTime v ≤ 6 := by
  unfold messageTime;split <;> decide

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
