import FastLDMI.Blocking.Pipe.ProjectVisit

/-! The concrete forward driver on a complete input comparison emits exactly the chronological child requests, through the same first winning call. -/

namespace FastLDMI.Blocking.Route.Pipe
open LDMI Finset Matrix Arms.Dag
open scoped symmDiff Matrix
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {S L P Q W U C : Finset I} {A : I → I → K} {x y z w ρ : I → K}
    {i j k a b s t q : I}
variable {D : I → I → K}
variable {B : I → I → K} {u v : I → K}
variable {T H R E V M N : Finset I} {f g p r c d : I → K}

variable {φ ψ : I → I}

variable {J : Finset I} {o : Arms.Dag.Order I}

variable {X : Type} {a₁ a₂ a₃ a₄ : X}
namespace Memo

variable {b₀ b₁ b₂ : Memo X I K}

variable {ord : I → X} {plan : Plan I K} {ans : Option (Plan I K)}

variable [LinearOrder X] {d : Arms.Dag.Order X} {e : X} {Z : Finset X}
    {tag : Option X}

variable {Y : Type} {okay : Y → Prop} {step : Deck.Child X Y I K}
    {y₀ y₁ : Y} {μ ν : List X} {c₀ c₁ c₂ : ℕ}

variable {c : Machine I X} {s₀ s₁ s₂ s₃ : Tape X I K Y}
    {q₀ q₁ : Reply I K} {tr : Lane.Tree I}

variable {p₀ p₁ p₂ : Notice X I K Y}

variable [DecidableEq K] {j₀ j₁ j₂ : Job I X K} {t₀ t₁ t₂ : Lane.Tree I}
variable {q : Argument I X K}

variable {j : Packet I X K} {z₀ z₁ : X → X}
    {sl : Lane I K} {tree : Lane.Tree I}

open Spool
namespace Conveyor
omit [Fintype I]

variable {sz sz₁ sz₂ : List (Chit I X K)} {hit : Bool}

variable {m m₁ m₂ : ActiveTape X I K} {q₀ q₁ q₂ q₃ : FullTape X Y I K}
    {a₀ a₁' a₂' : FullNotice X Y I K} {sink : Sink X Y I K}
    {J₀ J₁ J₂ : Journal X Y I K} {n : ℕ}

variable {parent : TaskB I X K} {scene : Face I X K} {trail : TrailB I X K}
    {hook : Hook I X K} {mode skip : Bool} {loan : Option (X × X)}
    {src dst via : Cursor I X K} {gas : Spool.Bill I}
    {letters : List (Mail X I K)} {drv : DriveB I X K}

variable {o₀ o₁ o₂ : List (Mail X I K)} {n₀ n₁ n₂ f₀ f₁ f₂ : ℕ}

variable {listed : Finset X} {δ : Deck I X} {b₃ : Memo X I K}
    {letter : Mail X I K}

variable {notice notice₀ notice₁ notice₂ : FullNotice X Y I K}

variable {right left : Face I X K}

theorem project_compare
    (p : Compare A S L c (logged sink) φ ψ q₀ q notice)
    (mode : Bool) (trail : TrailB I X K) :
    Turn (followB mode A S L c) mode c ⟨φ,Face.arg q,trail⟩ q₀ q.tree notice := by
  cases p with
  | skip g =>
    exact close_turn (bypass_turn (parent:=⟨φ,Face.arg q,trail⟩) g q.tree)
      (L \ S) ∅ ∅ ψ
  | flat h w g => exact close_turn (root_leaf h w g) (L \ S) ∅ ∅ ψ
  | @win e μ k t₁ t₂ p π h w l v r =>
    have f := root_open (φ:=φ) (ψ:=ψ) (trail:=trail) (k:=k) (t₁:=t₁)
      (A:=A) (T:=L \ S) h l
    have a := project_visit v mode (.first (Face.arg q) k (some (e,q.lender k)) trail)
    exact close_turn (f.early a r w) (L \ S) ∅ ∅ ψ
  | @cont e μ k t₁ t₂ p W b h w l v r g =>
    have f := root_open (φ:=φ) (ψ:=ψ) (trail:=trail) (k:=k) (t₁:=t₁)
      (A:=A) (T:=L \ S) h l
    have a := project_visit v mode (.first (Face.arg q) k (some (e,q.lender k)) trail)
    have d := project_visit g mode
      (.second (Face.arg q) k (some (e,q.lender k)) t₁.visited trail)
    exact close_turn (f.again a r d w (resumed_root (L:=L) (W:=W))) (L \ S) ∅ ∅ ψ

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
