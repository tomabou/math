import FastLDMI.Blocking.Pipe.Scalar.Tour

/-! The clock charges one final test per producer run and a fixed number of control operations per checkpoint. Each recursive resumption receives a separate allowance. -/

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

def rate (W : ℕ) := pumpUnit W + 70
def allowance (W : ℕ) (a : Spool.Bill I) (n : ℕ) := (a.ticks+2*n+1)*rate W

theorem overhead (g : w.size ≤ W) (a : Spool.Bill I)
    (t : cost ≤ (a.ticks+1)*pumpUnit w.size) :
    70+cost ≤ (a.ticks+1)*rate W := by
  have h : pumpUnit w.size ≤ pumpUnit W := by unfold pumpUnit;omega
  have d := t.trans (Nat.mul_le_mul_left (a.ticks+1) h)
  rw [rate,Nat.mul_add]
  omega

theorem absorb_time {b : Spool.Bill I} (g : w.size ≤ W)
    (t : cost ≤ (bill.ticks+1)*pumpUnit w.size) (z : u ≤ allowance W b m) :
    drain+cost+u+finishHere ≤ allowance W (bill.join b) (m+1) := by
  have v := Nat.add_le_add (overhead g bill t) z
  unfold allowance at v ⊢
  rw [←Nat.add_mul] at v
  refine le_trans (b:=70+cost+u) ?_ (v.trans (Nat.mul_le_mul_right _ ?_))
  · have : drain + finishHere ≤ 70 := by decide
    omega
  simp only [Bill.join];omega

theorem again_time {t' : ℕ} {b c : Spool.Bill I} (g : w.size ≤ W)
    (t : cost ≤ (bill.ticks+1)*pumpUnit w.size) (z : u ≤ allowance W b m)
    (r : t' ≤ allowance W c n) :
    drain+cost+u+resumeHere+t' ≤ allowance W ((bill.join b).join c) (m+1+n) := by
  have v := Nat.add_le_add (Nat.add_le_add (overhead g bill t) z) r
  unfold allowance at v ⊢
  rw [←Nat.add_mul,←Nat.add_mul] at v
  refine le_trans (b:=70+cost+u+t') ?_ (v.trans (Nat.mul_le_mul_right _ ?_))
  · have : drain + resumeHere ≤ 70 := by decide
    omega
  simp only [Bill.join];omega

def Tallied (W L : ℕ) (C : Finset I) (t : R) (win : Bool) (bill : Spool.Bill I)
    (n : ℕ) (run : MM.Result (ArrivalLog I D R)) :=
  ∃ d, DeliveryLog L C bill n d ∧ run.value = ⟨t,bill.stock C,win,d⟩ ∧
    run.cost ≤ allowance W bill n

def Checked (L cap : ℕ) (script : Script X K D W τ) :=
  ∀ ⦃s xs C t win a n fuel⦄, Drive L cap τ s xs C t win a n → n ≤ fuel →
    Tallied W L C t win a n (tour L cap fuel script s xs C)

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
