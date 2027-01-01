import FastLDMI.Blocking.Pipe.Scalar.SupplyRule

/-! For every controller run, including a truncated one, the actual request records precisely the fresh cache entries. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

variable [Fintype I] [Fintype X]
    {P Q R J B₁ B₂ : Type} {m n t u : ℕ}
    {f : P → Q} {g : P → R} {h : P → J}


open MM (Result)

open Control
namespace Numeric
variable {D : Type} {W : ℕ} {w : Zone I X K}
    {p : Driver I P Q R} {a b cap limit batch width depth : ℕ}

theorem pump_stored (code : Controller w p) (recpt : Receipt I K D Q) (l fuel : ℕ)
    (C : Finset I) (s : R) (xs : List P) :
    let d := (pump code recpt l fuel C s xs).value
    ∃ b, Stored C b d.request ∧ d.cache = b.stock C := by
  induction fuel using Nat.strong_induction_on generalizing C s xs with
  | h n ih =>
    cases n with
    | zero => rw [pump];exact ⟨_,Stored.empty _,(Bill.stock_empty _).symm⟩
    | succ n =>
      rw [pump.eq_def]
      dsimp only
      split
      next h =>
        cases xs with
        | nil => exact ⟨_,Stored.empty _,(Bill.stock_empty _).symm⟩
        | cons x xs => exact ih n (Nat.lt_succ_self n) _ _ _
      next e y h =>
        have v := ih (n+1-checkout l C e) (by have := checkout_pos l C e;omega)
          (register C e.column) y xs
        rw [register_eq] at v ⊢
        obtain ⟨b,t,r⟩ := v
        exact ⟨_,Stored.add (recpt:=recpt) t,by simpa only [Delivery.post,Bill.stock_join] using r⟩

theorem advance {C : Finset I} {b : Spool.Bill I} {q : Request I D} (h : Stored C b q) :
    Disjoint C q.columns.toFinset ∧ C ∪ q.columns.toFinset = b.stock C := by
  rw [h.domain,Bill.stock]
  exact ⟨disjoint_sdiff_self_right,by ext;simp⟩

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
