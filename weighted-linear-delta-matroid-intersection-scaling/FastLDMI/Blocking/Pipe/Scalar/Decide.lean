import FastLDMI.Blocking.Pipe.Scalar.Interrogate

/-! The algorithm locates the first successful root position and reruns that prefix. On exhaustion the sentinel one past the list length selects the complete list. -/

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

variable {v₁ v₂ : J} {z₀ : R × J} {bill₁ bill₂ : Spool.Bill I}
    {parent : Script X K D W τ} {child : Script X K D W v}
    {bound : w.size ≤ W}

variable {limit mask n₁ n₂ budget path lo hi index amount : ℕ}
    {w₀ : Assembly I P}
    {script : Script X K D W w₀.stack}
    {logs : List (Ledger I D)} {times : List (Spool.Bill I × ℕ)}

open Control

theorem cutoff_take (p : Served win xs us) : us.take (cutoff win xs us) = xs := by
  cases win with
  | false => rw [←p.endOfInput rfl];simp [cutoff]
  | true =>
    obtain ⟨d,rfl⟩ := p.includes
    simp [cutoff]

theorem final_query (k : ℕ) (e : 0 < limit) (t : Test w₀ xs win bill) (p : Served win xs us) :
    ∃ b n, Range w₀ k limit bill b n ∧ Query w₀ k limit
      (us.take (cutoff win xs us)) win b n ∧ bill.columns ⊆ b.columns := by
  have d : Served win xs xs := ⟨⟨[],by simp⟩,fun _ => rfl⟩
  have u := schedule (root:=w₀.stack) (s:=w₀.init) t d k e ∅
  obtain ⟨v,b,n,y,j,g,h,_⟩ := u
  rw [cutoff_take p]
  exact ⟨b,n,⟨g,h⟩,⟨v,y⟩,j⟩

structure Decision (I D : Type) where
  position : ℕ
  answer : Bool
  cache : Finset I
  record : List (Ledger I D)

def searchSetup := sendArgs 1 + 2*arith1 + sendArgs 3 + fetch1 +
  sendArgs 1 + 4*fetch1 + push1 + returnArgs 5

def decidePrefix (axis : Axis I) (script : Script X K D W w₀.stack)
    (k limit budget : ℕ) (data : List P) : MM.Result (Decision I D) :=
  let n := lengthRun data
  let q := locateRun axis script k limit budget data (n.value+1) 0 (n.value+1)
  let v := restart axis script k limit budget data q.value.position
  ⟨⟨q.value.position,v.value.answer,v.value.cache,v.value.ledger::q.value.record⟩,
    searchSetup + n.cost + q.cost + v.cost⟩

def searches (n : ℕ) := Nat.clog 2 (n+2) + 1

def decisionBound (width names num limit depth gas : ℕ) :=
  searchSetup + 8*num + 3 + searchDone +
    searches num * testCharge width names num limit depth gas

structure Complete (k limit width names num depth : ℕ)
    (win : Bool) (index : ℕ) (a : Spool.Bill I) (r : MM.Result (Decision I D)) : Prop where
  position : r.value.position = index
  answer : r.value.answer = win
  fetched : a.columns ⊆ r.value.cache
  runs : r.value.record.length ≤ searches num
  volume : ∀ l ∈ r.value.record, Regulated k limit depth (totalGas k limit depth a) l
  time : r.cost ≤ decisionBound width names num limit depth (totalGas k limit depth a)

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
