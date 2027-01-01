import FastLDMI.Blocking.Pipe.CoherentStack

/-! Local read permissions. The available set F consists of already attached ordinary columns. A branch is permitted to use its peer and the just-delivered pivot. -/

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

def marked (φ : I → I) (F : Finset I) (U : Finset I) := U.image φ ⊆ F

def under (T : Finset I) (φ : I → I) (F : Finset I) (q : TaskB I X K) :=
  q.φ = φ ∧ q.set T F

def Clear (T : Finset I) (φ : I → I) (F : Finset I) : Cursor I X K → Prop
  | .idle _ _ => True
  | .start q _ | .read q _ | .bottom q _ | .flat q _ _ _
  | .walk q _ _ _ _ _ _ | .pop q _ _ _ _ => under T φ F q
  | .branch q _ k => under T φ F q ∧ k ∈ T ∧ φ k ∈ F
  | .swallow q _ _ V | .confirm q _ V => under T φ F q ∧ marked φ F V
  | .back ψ _ h V => ψ = φ ∧ h.set T φ F ∧ marked φ F V

def Attached (T : Finset I) (φ : I → I) (F : Finset I) : Chit I X K → Prop
  | .item _ _ => False
  | .leaf => True
  | .fork k => k ∈ T ∧ φ k ∈ F

theorem under.mono (h : under T φ F₀ parent) (d : F₀ ⊆ F₁) :
    under T φ F₁ parent := ⟨h.1,TaskB.grow h.2 d⟩

theorem Clear.grow (h : Clear T φ F₀ src) (d : F₀ ⊆ F₁) :
    Clear T φ F₁ src := by
  cases src with
  | idle => trivial
  | start | read | bottom | flat | walk | pop => exact under.mono h d
  | branch => exact ⟨under.mono h.1 d,h.2.1,d h.2.2⟩
  | swallow | confirm => exact ⟨under.mono h.1 d,Subset.trans h.2 d⟩
  | back => exact ⟨h.1,TrailB.grow h.2.1 d,Subset.trans h.2.2 d⟩

theorem under.face (h : under T φ F₀ parent) : parent.face.set T φ F₀ :=
  h.1 ▸ h.2.1

theorem under.tail (h : under T φ F₀ parent) : parent.tail.set T φ F₀ :=
  h.1 ▸ h.2.2

theorem under.confirm (h : under T φ F₀ parent) :
    Clear T φ F₀ (.confirm parent m ∅) :=
  ⟨h,by simp [marked]⟩

theorem under.exit (h : under T φ F₀ parent) :
    Clear T φ F₀ (onExit parent m skip) := by
  unfold onExit
  split <;> exact ⟨h,by simp [marked]⟩

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
