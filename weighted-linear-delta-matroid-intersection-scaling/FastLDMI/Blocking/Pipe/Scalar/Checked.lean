import FastLDMI.Blocking.Pipe.Scalar.Drain

/-! Finite stack execution theorem. The exact same program supplies the answer, the binding of every requested column to a unique dispatch, and the scalar running time. -/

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

theorem checked_finish (W L cap : ℕ) :
    Checked L cap (Script.finish (I:=I) (X:=X) (K:=K) (D:=D) (W:=W)) := by
  intro s xs C t win a n fuel h b
  cases h <;> refine ⟨.done,deliverEmpty L C,?_⟩ <;>
    rw [tour] <;>
    simp only [atEnd,List.isEmpty_nil,List.isEmpty_cons,Bool.not_true,Bool.not_false,
      Bill.stock,union_empty,allowance,Bill.empty,Nat.zero_add,Nat.mul_zero,one_mul] <;>
    constructor <;> first | trivial | change 8 ≤ rate W;unfold rate;omega

theorem checked_layer (g : w.size ≤ W) (rc : Receipt I K D Q)
    (code : Controller w p) (d : Checked L₀ cap child) :
    Checked L₀ cap (.layer g rc code child) := by
  intro s xs C t win a n fuel h b
  change Push _ _ _ _ _ _ _ _ _ _ _ at h
  induction h generalizing fuel with
  | win first low =>
    cases fuel with
    | zero => omega
    | succ u => exact absorb_result code rc g first (d low (by omega : _ ≤ u)) rfl
  | idle first low =>
    cases fuel with
    | zero => omega
    | succ u => exact absorb_result code rc g first (d low (by omega : _ ≤ u)) rfl
  | again first low _ ih =>
    cases fuel with
    | zero => omega
    | succ u =>
      exact resume_result code rc g first (d low (by omega : _ ≤ u)) (ih (by omega))

theorem Script.checked (c : Script X K D W τ) (L cap : ℕ) : Checked L cap c := by
  induction c with
  | finish => exact checked_finish W L cap
  | layer g rc code _ ih => exact checked_layer g rc code ih

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
