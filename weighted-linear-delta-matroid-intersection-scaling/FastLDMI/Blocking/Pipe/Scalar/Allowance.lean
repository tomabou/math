import FastLDMI.Blocking.Pipe.Scalar.Checked

/-! Per-run credit bounds. A coarse public upper bound controls the safety counter only. Running time and list volume are instead bounded by the actual stopping prefix. -/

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

def totalGas (k limit depth : ℕ) (a : Spool.Bill I) :=
  a.gas k ∅ + Spool.slack k limit depth

def maxCalls (limit depth gas : ℕ) := (depth*(gas+limit))/limit

def perTest (W limit depth gas : ℕ) :=
  (gas + 2*maxCalls limit depth gas + 1) * rate W

def guard (limit depth budget : ℕ) := depth * (budget + limit)

structure Regulated (k limit depth gas : ℕ) (u : Ledger I D) : Prop where
  volume : k*u.size ≤ gas
  sends : u.count*limit ≤ depth*(gas+limit)
  valid : ∃ C, Ledger.Fresh ∅ u C

theorem guard_ok (g : Range w₀ L₀ limit bill bill₁ n) (e : 0 < limit)
    (h : totalGas L₀ limit w₀.clock bill ≤ budget) :
    n ≤ guard limit w₀.clock budget := by
  have a : bill₁.gas L₀ ∅ ≤ budget := g.gas.trans h
  exact (Nat.le_mul_of_pos_right _ e).trans (g.sends.trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right a _)))

theorem tally_bounds {out : MM.Result (ArrivalLog I D w₀.State)} {r : w₀.State}
    (z : Tallied W L₀ ∅ r win bill₁ n out) (g : Range w₀ L₀ limit bill bill₁ n)
    (e : 0 < limit) :
    out.value.answer = win ∧ out.value.cache = bill₁.columns ∧
    Regulated L₀ limit w₀.clock (totalGas L₀ limit w₀.clock bill) out.value.ledger ∧
    out.cost ≤ perTest W limit w₀.clock (totalGas L₀ limit w₀.clock bill) := by
  obtain ⟨l,t,u,c⟩ := z
  have d := g.sends.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right g.gas _))
  have m := (Nat.le_div_iff_mul_le e).mpr d
  rw [u]
  refine ⟨rfl,empty_union _,⟨?_,?_,_,t.clean⟩,?_⟩
  · exact (Nat.le_add_left _ _).trans (t.size.trans g.gas)
  · rw [t.calls];exact d
  exact c.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right
    (Nat.add_le_add ((bill₁.ticks_le L₀ ∅).trans g.gas) (Nat.mul_le_mul_left _ m)) _))

def experiment (script : Script X K D W w₀.stack) (k limit budget : ℕ)
    (xs : List P) :=
  tour k limit (guard limit w₀.clock budget) script w₀.init xs ∅

theorem experiment_ok (g : Range w₀ L₀ limit bill bill₁ n) (e : 0 < limit)
    (h : totalGas L₀ limit w₀.clock bill ≤ budget)
    (r : Query w₀ L₀ limit xs win bill₁ n) (script : Script X K D W w₀.stack) :
    let x := experiment script L₀ limit budget xs
    x.value.answer = win ∧ x.value.cache = bill₁.columns ∧
    Regulated L₀ limit w₀.clock (totalGas L₀ limit w₀.clock bill) x.value.ledger ∧
    x.cost ≤ perTest W limit w₀.clock (totalGas L₀ limit w₀.clock bill) := by
  obtain ⟨t,v⟩ := r
  exact tally_bounds (script.checked _ _ v (guard_ok g e h)) g e

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
