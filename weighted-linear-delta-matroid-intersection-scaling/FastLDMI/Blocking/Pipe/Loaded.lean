import FastLDMI.Blocking.Pipe.Located

/-! Cache permissions for provisional palette classes. A closed union of already delivered classes always has its minimum on hand, even when it was taken from the first subrequest. -/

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

variable {F₀ F₁ : Finset I}

def OnHand (T : Finset I) (φ : I → I) (F U : Finset I) :=
  Full T φ U ∧ U.image φ ⊆ F

theorem OnHand.empty : OnHand T φ F₀ ∅ := ⟨.empty,by simp⟩

theorem OnHand.members (h : φ k ∈ F₀) : OnHand T φ F₀ (fiber T φ k) := by
  refine ⟨fiber_full ..,image_subset_iff.mpr ?_⟩
  intro i m
  rw [(in_fiber.mp m).2];exact h

theorem OnHand.merge (h : U.image φ ⊆ F₀) : OnHand T φ F₀ (cluster T φ U) :=
  ⟨cluster_full,image_subset_iff.mpr fun _ m => h (in_cluster.mp m).2⟩

theorem OnHand.join (s : OnHand T φ F₀ U) (t : OnHand T φ F₀ V) : OnHand T φ F₀ (U ∪ V) :=
  ⟨s.1.union t.1,by rw [image_union];exact union_subset s.2 t.2⟩

theorem OnHand.grow (s : OnHand T φ F₀ U) (d : F₀ ⊆ F₁) : OnHand T φ F₁ U :=
  ⟨s.1,s.2.trans d⟩

theorem OnHand.pin (g : Scheme T H φ A) (s : OnHand T φ F₀ U) (m : i ∈ U) :
    pin U i ∈ F₀ := by
  have f := pin_minimal m
  rw [←f.fixed g s.1]
  exact s.2 (mem_image_of_mem _ f.1)

structure Armed (T : Finset I) (φ : I → I) (F : Finset I) (sl : Lane I K) : Prop where
  left : OnHand T φ F sl.l
  right : OnHand T φ F sl.r
  peer : sl.j ∈ F

theorem Armed.seats (h : Armed T φ F₀ sl) : OnHand T φ F₀ sl.Seats := h.left.join h.right

theorem Armed.mono (h : Armed T φ F₀ sl) (m : F₀ ⊆ F₁) : Armed T φ F₁ sl :=
  ⟨h.left.grow m,h.right.grow m,m h.peer⟩

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
