import FastLDMI.Blocking.Pipe.Turn

/-! Under a bypass, a winning prefix consumes zero split tags. Only a confirmed loss drains the skipped subtree. -/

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

theorem bypass_turn (p : Bypass c L (logged sink) q₀ parent.face.left
    (parent.face.right c) q₁ ans R tree) (tr : Lane.Tree I) :
    PreTurn (followB mode A S L c) mode c parent q₀ tr
      (Notice.out q₁ (parent.face.right c) ans R tree) := by
  have h := Pass.nop (drv:=followB mode A S L c) (src:=.start parent (trim q₀)) rfl
    (bypass_project (A:=A) (S:=S) p parent mode)
  cases ans with
  | some plan =>
    exact ⟨[],Screened.skipped _,(h.full _).relax (Subset.refl _)
      (by simp only [Notice.out,List.length_nil];omega) le_rfl⟩
  | none =>
    have g := swallow_tree (A:=A) (S:=S) (L:=L) (c:=c) (mode:=mode) (parent:=parent)
      (m:=trim q₁) tr ∅ 0 q₁.child.log
    rw [union_empty] at g
    have k := h.cont g
    simp only [List.nil_append,union_empty] at k
    exact ⟨_,Screened.all tr subset_union_right,k.relax (Subset.refl _)
      (by simp only [Notice.out];omega) (Nat.zero_le _)⟩

theorem clean_start (h : Clean c q₀ parent.face.left (parent.face.right c))
    (l : Pass (followB mode A S L c) mode c (.read parent (trim q₀)) dst sz
      q₀.child.log o₁ hit R n₀ f₀) :
    Pass (followB mode A S L c) mode c (.start parent (trim q₀)) dst sz
      q₀.child.log o₁ hit R (1+n₀) f₀ :=
  Pass.nop (by rw [followB,choose_open h]) l

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
