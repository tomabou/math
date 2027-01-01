import FastLDMI.Blocking.Pipe.Swallow

/-! The projected evaluation of a complete comparison. Its consumed preorder prefix is shared with the producer. Actual mask propagation changes neither the control state nor the serial. -/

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

def budgetB (sz : List (Chit I X K)) (v : ℕ) := 12*sz.length + 6 + 3*v

def Turn (drv : DriveB I X K) (mode : Bool) (c : Machine I X)
    (parent : TaskB I X K) (q₀ : FullTape X Y I K) (tree : Lane.Tree I)
    (a : FullNotice X Y I K) :=
  ∃ sz, Screened tree sz (wins a.reply) a.paid ∧
    Pass drv mode c (.start parent (trim q₀))
      (.back parent.φ (trim a.next) parent.tail tree.visited)
      sz q₀.child.log a.next.child.log (wins a.reply) a.paid (budgetB sz a.visits) sz.length

def reward (hit : Bool) (R : Finset I) (tree : Lane.Tree I) :=
  if hit then R else R ∪ tree.visited

theorem reward_sub (hit : Bool) (R : Finset I) (tree : Lane.Tree I) :
    R ⊆ reward hit R tree := by
  unfold reward
  split
  · exact Subset.refl _
  exact subset_union_left

def PreTurn (drv : DriveB I X K) (mode : Bool) (c : Machine I X)
    (parent : TaskB I X K) (q₀ : FullTape X Y I K) (tree : Lane.Tree I)
    (a : FullNotice X Y I K) :=
  ∃ sz, Screened tree sz (wins a.reply) (reward (wins a.reply) a.paid tree) ∧
    Pass drv mode c (.start parent (trim q₀))
      (.confirm parent (trim a.next) tree.visited)
      sz q₀.child.log a.next.child.log (wins a.reply) a.paid
      (12*sz.length+5+3*a.visits) sz.length

theorem close_turn (h : PreTurn (followB mode A S L c) mode c parent q₀ tree notice)
    (T U V : Finset I) (ψ : I → I) :
    Turn (followB mode A S L c) mode c parent q₀ tree
      ((notice.seal T ψ parent.face.left (parent.face.right c) U V).retire tree.visited) := by
  obtain ⟨sz,sc,p⟩ := h
  cases notice with
  | mk next reply paid visits =>
    cases reply with
    | win π =>
      exact ⟨sz,sc,(p.full _).relax (Subset.refl _) (by
        simp [budgetB,Notice.retire,Notice.seal,Notice.confirm,cover]) le_rfl⟩
    | loss W =>
      let w := cluster T ψ (U ∪ W ∪ V)
      have g := p.next
        (dst:=.back parent.φ
          (trim (next.attach parent.face.left (parent.face.right c) w)) parent.tail tree.visited)
        (by intro;rw [trim_attach];rfl)
      exact ⟨sz,sc,g.relax subset_union_left (by
        simp [budgetB,Notice.retire,Notice.seal,Notice.confirm,cover]) le_rfl⟩

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
