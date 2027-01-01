import FastLDMI.Blocking.Pipe.Scalar.Stored

/-! Termination, queue values, and full cost of the pump all come from the same execution. There is a final test at the end of each batch. -/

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

theorem pump_spec (k : Controller w p) (rc : Receipt I K D Q)
    (h : Burst p L₀ cap cache s xs r us ys hard bill) :
    ∃ q, Stored cache bill q ∧
      (pump k rc L₀ cap cache s xs).value = ⟨bill.stock cache,r,us,ys,hard,q⟩ ∧
      (pump k rc L₀ cap cache s xs).cost ≤ (bill.ticks+1)*pumpUnit w.size := by
  induction h with
  | stop =>
    refine ⟨.empty,.empty _,?_⟩
    rw [pump.eq_def]
    simp only [Bill.stock,union_empty,Bill.empty,Nat.zero_add,one_mul,Delivery.stop]
    exact ⟨trivial,stop_limit w⟩
  | @idle C s f n e =>
    refine ⟨.empty,.empty _,?_⟩
    rw [pump_empty e]
    simp only [Bill.stock,union_empty,Bill.empty,Nat.zero_add,one_mul,Delivery.stop]
    exact ⟨trivial,wait_limit k s⟩
  | @take C s f x xs t us ys n hard a e _ ih =>
    obtain ⟨q,b,v,g⟩ := ih
    refine ⟨q,b.take,?_⟩
    rw [pump_take e]
    simp only [v,Bill.stock_join]
    constructor
    · simp [Bill.stock,Bill.tick]
    have y := Nat.add_le_add (take_limit k s x) g
    change _ ≤ (1+a.ticks+1)*_
    rw [show 1+a.ticks+1 = 1+(a.ticks+1) by omega,Nat.add_mul,one_mul]
    exact y
  | @give C s t e xs u us ys n hard a d _ ih =>
    obtain ⟨q,b,v,g⟩ := ih
    refine ⟨q.insert rc C e,b.add,?_⟩
    rw [pump_give d]
    simp only [v,Bill.stock_join,Delivery.post,optPush_eq]
    refine ⟨trivial,?_⟩
    change _ ≤ (1+a.ticks+1)*_
    rw [show 1+a.ticks+1 = 1+(a.ticks+1) by omega,Nat.add_mul,one_mul]
    exact Nat.add_le_add (give_limit k s rc C e) g

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
