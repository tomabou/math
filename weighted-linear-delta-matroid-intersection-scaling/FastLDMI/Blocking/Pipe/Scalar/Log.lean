import FastLDMI.Blocking.Pipe.Scalar.PumpSpec

/-! A tree records the checkpoint calls in depth-first order. It is built by a bounded number of pointer writes per dispatch and carries the ordinary and pair request lists for that dispatch. -/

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

inductive Ledger (I D : Type) where
  | done
  | send : Request I D → Ledger I D → Ledger I D → Ledger I D

namespace Ledger

def count : Ledger I D → ℕ
  | .done => 0
  | .send _ a b => a.count + 1 + b.count

def size : Ledger I D → ℕ
  | .done => 0
  | .send q a b => q.size + a.size + b.size

def serial : Ledger I D → List (Request I D)
  | .done => []
  | .send q a b => q::a.serial ++ b.serial

theorem serial_count (t : Ledger I D) : t.serial.length = t.count := by
  induction t with
  | done => rfl
  | send q a b x y => simp [serial,count,x,y];omega

theorem serial_size (t : Ledger I D) : (t.serial.map Request.size).sum = t.size := by
  induction t with
  | done => rfl
  | send q a b x y => simp [serial,size,x,y,Nat.add_assoc]

inductive Fresh : Finset I → Ledger I D → Finset I → Prop
  | done {C} : Fresh C .done C
  | send {C E F q a b} :
      q.columns.Nodup → Disjoint C q.columns.toFinset →
      Fresh (C ∪ q.columns.toFinset) a E → Fresh E b F →
      Fresh C (.send q a b) F

end Ledger

structure DeliveryLog (L : ℕ) (C : Finset I) (a : Spool.Bill I)
    (n : ℕ) (t : Ledger I D) : Prop where
  clean : Ledger.Fresh C t (a.stock C)
  calls : t.count = n
  size : a.ticks + L*t.size ≤ a.gas L C

theorem deliverEmpty (L : ℕ) (C : Finset I) :
    DeliveryLog L C .empty 0 (.done (D:=D)) := by
  refine ⟨?_,rfl,?_⟩
  · rw [Bill.stock_empty];exact .done
  simp [Ledger.size,Bill.empty,Bill.gas]

theorem deliverJoin {a b c : Spool.Bill I} {q : Request I D} {u v : Ledger I D}
    (x : Stored cache a q)
    (y : DeliveryLog L₀ (a.stock cache) b m u)
    (z : DeliveryLog L₀ ((a.join b).stock cache) c n v) :
    DeliveryLog L₀ cache ((a.join b).join c) (m+1+n) (.send q u v) := by
  refine ⟨?_,by simp [Ledger.count,y.calls,z.calls],?_⟩
  · rw [Bill.stock_join]
    apply Ledger.Fresh.send (E:=(a.join b).stock cache) x.simple
    · rw [x.domain];exact (sdiff_disjoint).symm
    · rw [x.domain,Bill.stock_join,union_sdiff_self_eq_union]
      exact y.clean
    exact z.clean
  rw [Bill.gas_join,Bill.gas_join]
  have h := x.gas L₀
  have t := y.size
  have d := z.size
  simp only [Ledger.size,Bill.join,Nat.mul_add] at d ⊢
  omega

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
