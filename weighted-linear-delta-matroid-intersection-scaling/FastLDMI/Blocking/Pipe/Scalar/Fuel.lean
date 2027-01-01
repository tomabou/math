import FastLDMI.Blocking.Pipe.Scalar.DecisionSpec

/-! A public polynomial bound for the recursion guard. Its evaluation uses just sizes and index arithmetic. The execution charge does not pay the value of the guard. -/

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

variable {bids : List (Bid D I K)} {out : Ending D link} {loads : List Census}
    {m₀ : Bool} {port : Ports X} {stamp : ℕ → X}

def stockBound (storage depth : ℕ) := depth*(6000*(storage+1)) + 6*storage

def publicBudget (storage depth k limit : ℕ) :=
  let u := stockBound storage depth
  u + k*u + Spool.slack k limit (7*depth+3)

theorem load_guard {v : Census} (h : Census.controlled cap v) :
    freight v ≤ 6000*(cap+1) ∧ v.retained ≤ 6000*(cap+1) := by
  obtain ⟨r,_,d,s,t⟩ := h
  unfold serialBudget at r t
  unfold freight loadB
  omega

theorem loads_guard (h : ∀ v ∈ loads, Census.controlled cap v) (z : cap ≤ n) :
    (loads.map freight).sum ≤ loads.length*(6000*(n+1)) ∧
    (loads.map Census.retained).sum ≤ loads.length*(6000*(n+1)) := by
  induction loads with
  | nil => simp
  | cons v vs ih =>
    obtain ⟨a,b⟩ := ih (fun u d => h u (List.mem_cons_of_mem _ d))
    obtain ⟨g,w⟩ := load_guard (h v (List.mem_cons_self ..))
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    rw [Nat.succ_mul vs.length]
    omega

theorem fuel_bound
    (t : Timed m₀ c A S L μ port cap hs stamp bids out loads bill)
    (s : Scan c.row S L stamp link link.first c.base bids out)
    (v : 2 * Fintype.card I + 2 * bids.length + hs.length ≤ cap) (k limit : ℕ) :
    totalGas k limit (7*hs.length+3) bill ≤ publicBudget cap hs.length k limit := by
  have n := s.storage v
  have d := s.log.2.1
  obtain ⟨r,l,_⟩ := t.size
  obtain ⟨a,b⟩ := loads_guard l n
  rw [r] at a b
  have p := t.ticks
  have q := t.full
  have z := card_le_card t.columns
  have h : bill.ticks ≤ stockBound cap hs.length ∧
      bill.full + bill.columns.card ≤ stockBound cap hs.length := by
    unfold Ending.volume at n
    unfold stockBound
    split at q <;> omega
  unfold totalGas publicBudget
  rw [Bill.unspent]
  exact Nat.add_le_add_right (Nat.add_le_add h.1 (Nat.mul_le_mul_left _ h.2)) _

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
