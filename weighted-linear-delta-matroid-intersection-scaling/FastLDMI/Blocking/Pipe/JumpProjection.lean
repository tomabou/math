import FastLDMI.Blocking.Pipe.PostPass

/-! Bypass dispatch checks the same component and representative tests as the certified subroutine, before exposing a new tree tag. -/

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

theorem relay_project (p : Relay c L (logged sink) q₀ a₁ a₂ q₁ ans R tree)
    (parent : TaskB I X K) (mode : Bool) :
    Pass (followB mode A S L c) mode c
      (relayB c parent (trim q₀) a₁ a₂) (onExit parent (trim q₁) true)
      [] q₀.child.log q₁.child.log ans.isSome R (3*tree.splits+3) 0 := by
  cases p with
  | run h g =>
    have f := submit_project (A:=A) (S:=S) g parent true mode .stop
    have o : ∀ a, (restorePair q₁ L a₁ a₂ a).isSome = a.isSome := by intro a;cases a <;> rfl
    rw [o]
    exact f.next (fun _ => rfl)

theorem choose_same (h : q₀.book.key a₁ = q₀.book.key a₂) :
    chooseB c parent (trim q₀) a₁ a₂ = onExit parent (trim q₀) true :=
  if_pos h

theorem choose_open (h : Clean c q₀ a₁ a₂) :
    chooseB c parent (trim q₀) a₁ a₂ = .read parent (trim q₀) := by
  obtain ⟨e,l,r⟩ := h
  have k : (trim q₀).book.key = q₀.book.key := rfl
  simp only [chooseB,k,trim_proxy,if_neg e,l,r,if_true]

theorem bypass_project (p : Bypass c L (logged sink) q₀ a₁ a₂ q₁ ans R tree)
    (parent : TaskB I X K) (mode : Bool) :
    Pass (followB mode A S L c) mode c
      (chooseB c parent (trim q₀) a₁ a₂) (onExit parent (trim q₁) true)
      [] q₀.child.log q₁.child.log ans.isSome R (3*tree.splits+3) 0 := by
  have k : (trim q₀).book.key = q₀.book.key := rfl
  cases p with
  | same h =>
    rw [choose_same h]
    exact Pass.stay.relax (Subset.refl _) (Nat.zero_le _) le_rfl
  | right e g =>
    have h : c.proxy q₀ a₂ ≠ none := by cases g;assumption
    simp only [chooseB,k,trim_proxy,if_neg e,if_neg h]
    exact relay_project g parent mode
  | left e r g =>
    have h : c.proxy q₀ a₁ ≠ none := by cases g;assumption
    simp only [chooseB,k,trim_proxy,if_neg e,if_neg h,r,if_true]
    exact relay_project g parent mode

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
