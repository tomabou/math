import FastLDMI.Blocking.Pipe.OpenedRoute

/-! Entering a split consumes a single additional tag. A success in the first child ends the parent computation, leaving the second subtree entirely speculative. -/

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

theorem Opens.pass (h : Opens A (L \ S) c parent q₀ k loan left q₁)
    (w : Pass (followB mode A S L c) mode c
      (.start (parent.first left k loan) (trim q₁)) dst sz q₁.child.log o₁ hit R n₀ f₀) :
    Pass (followB mode A S L c) mode c (.start parent (trim q₀)) dst
      (.fork k::sz) q₀.child.log o₁ hit R (3+n₀) (1+f₀) := by
  rw [h.log] at w
  have b := Pass.combine (drv:=followB mode A S L c) (src:=.branch parent (trim q₀) k)
    (a:=weight A k parent.face) (by rw [followB,h.state]) w
  have g := Pass.peek (drv:=followB mode A S L c) (src:=.read parent (trim q₀))
    (u:=.fork k) (p:=dig parent (trim q₀)) rfl b
  refine (clean_start h.clean g).relax (Subset.refl _) (by omega) ?_
  exact Nat.add_le_add_right (by cases (decide (weight A k parent.face ≠ 0)) <;> decide) _

theorem Opens.early (h : Opens A (L \ S) c parent q₀ k loan left q₁)
    (w : Turn (followB mode A S L c) mode c
      (parent.first left k loan) q₁ t₁ notice) (r : notice.reply = .win plan)
    (u : tree = .fork k t₁ t₂) :
    PreTurn (followB mode A S L c) mode c parent q₀ tree
      (wonNotice A S L ψ k notice plan) := by
  obtain ⟨sz,v,p⟩ := w
  rw [r] at v p
  subst tree
  have f := h.pass p
  refine ⟨_,v.early (mem_insert_self _ _) (subset_insert ..),
    (f.full _).relax (subset_insert ..) ?_ ?_⟩
  · simp only [wonNotice,budgetB,List.length_cons]
    omega
  simp only [List.length_cons];omega

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
