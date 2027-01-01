import FastLDMI.Blocking.Pipe.Scalar.Script

/-! A single mutable bit table is threaded linearly through the entire stack. Recording a previously unknown address reads one bit and writes at most one bit. The proof-level column set is never formed by a union in the execution. -/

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

namespace Control
def fetch1 : ℕ := 1
def store1 : ℕ := 1
def test1 : ℕ := 1
def arith1 : ℕ := 1
def pass1 : ℕ := 1
def push1 := store1 + store1 + store1
def pair2 := store1 + store1
def sendArgs (n : ℕ) := n*pass1 + pass1
def returnArgs (n : ℕ) := n*store1 + pass1
end Control

open Control

def register (C : Finset I) : Option I → Finset I
  | none => C
  | some i => insert i C

def unseen (C : Finset I) : Option I → Option I
  | none => none
  | some i => if i ∈ C then none else some i

def checkout (L : ℕ) (C : Finset I) (e : Pulse I Q) :=
  let a := if e.whole then 1 + L else 1
  if (unseen C e.column).isSome then a + L else a

theorem register_bit (C : Finset I) (i j : I) :
    j ∈ register C (some i) ↔ j = i ∨ j ∈ C :=
  mem_insert

theorem register_eq (C : Finset I) (e : Pulse I Q) :
    register C e.column = e.bill.stock C := by
  unfold Bill.stock Pulse.bill
  cases e.column <;> simp [register]

theorem unseen_count (C : Finset I) (e : Pulse I Q) :
    (unseen C e.column).toList.length = (e.bill.columns \ C).card := by
  rcases e with ⟨o,t,b⟩
  cases t with
  | none => simp [unseen,Pulse.bill]
  | some i =>
    by_cases h : i ∈ C
    · have z : ({i} : Finset I) \ C = ∅ := sdiff_eq_empty_iff_subset.mpr (by simpa)
      simp [unseen,Pulse.bill,h,z]
    have z : ({i} : Finset I) \ C = {i} := sdiff_eq_self_of_disjoint
      (by simpa [disjoint_singleton_left])
    simp [unseen,Pulse.bill,h,z]

theorem checkout_eq (L : ℕ) (C : Finset I) (e : Pulse I Q) :
    checkout L C e = e.bill.gas L C := by
  rw [Bill.gas,←unseen_count]
  change checkout _ _ _ = 1 + L * (e.whole.toNat + _)
  unfold checkout
  cases unseen C e.column <;> cases e.whole <;> simp <;> omega

theorem checkout_pos (L : ℕ) (C : Finset I) (e : Pulse I Q) :
    1 ≤ checkout L C e := by
  rw [checkout_eq];exact (e.price L C).1

/-- Lookup, prefetch flag and table update. For a new address the returned
index is kept in the caller's temporary register, then put on its local list. -/
def checkTime (C : Finset I) (e : Pulse I Q) :=
  fetch1 + test1 + (if e.whole then arith1 else pass1) + fetch1 + test1 +
  match e.column with
  | none => pass1
  | some i => fetch1 + fetch1 + test1 +
      if i ∈ C then pass1 else store1 + arith1 + pass1 + push1

theorem checkTime_bound (C : Finset I) (e : Pulse I Q) :
    checkTime C e ≤ 15 := by
  unfold checkTime
  cases e.column <;> cases e.whole <;> simp only [Bool.false_eq_true,if_false,if_true]
  all_goals first | decide | split <;> decide

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
