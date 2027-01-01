import FastLDMI.Blocking.Pipe.Offered

/-! Erase all evidence masks and replace the child by an advancing serial. The equalities below apply also to comparisons with empty exits. -/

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

abbrev ActiveTape (X I K : Type) := Tape X I K ℕ
abbrev FullTape (X Y I K : Type) := Tape X I K (Journal X Y I K)
abbrev FullNotice (X Y I K : Type) := Notice X I K (Journal X Y I K)

variable {m m₁ m₂ : ActiveTape X I K} {q₀ q₁ q₂ q₃ : FullTape X Y I K}
    {a₀ a₁' a₂' : FullNotice X Y I K} {sink : Sink X Y I K}
    {J₀ J₁ J₂ : Journal X Y I K} {n : ℕ}

def strip (b : Memo X I K) : Memo X I K := {b with mask := fun _ => ∅}

def trim (s : FullTape X Y I K) : ActiveTape X I K :=
  ⟨strip s.book,s.listed,s.child.serial,s.spare⟩

def tie (s : ActiveTape X I K) (a b : X) := s.attach a b ∅

@[simp] theorem strip_add :
    strip (b₀.add a₁ x) = (strip b₀).add a₁ x := by
  simp only [strip,add]
  congr 1
  funext i
  by_cases e : i = a₁ <;> simp [e]

@[simp] theorem strip_link :
    strip (b₀.link a₁ a₂ U) = (strip b₀).link a₁ a₂ ∅ := by
  simp only [strip,link]
  congr 1
  funext i
  simp [joined,hold]

@[simp] theorem strip_commit (r : Reply I K) : strip (commit b₀ a₁ r) = strip b₀ := by
  cases r <;> simp [strip,commit,record_key] <;> exact ⟨rfl,rfl⟩

@[simp] theorem trim_admit :
    trim (q₀.admit a₁ x) = (trim q₀).admit a₁ x := by
  simp only [Tape.admit]
  change trim (if a₁ ∈ q₀.book.used then _ else _) = if a₁ ∈ q₀.book.used then _ else _
  split <;> simp [trim]

@[simp] theorem trim_start :
    trim (j.start q₀) = j.start (trim q₀) := by simp [Packet.start]

@[simp] theorem trim_write (h : Bool) :
    trim (q₀.write a₁ μ x h) = (trim q₀).write a₁ μ x h := by
  simp [Tape.write,trim]

@[simp] theorem trim_attach :
    trim (q₀.attach a₁ a₂ U) = tie (trim q₀) a₁ a₂ := by
  simp [Tape.attach,Tape.transfer,trim,tie]

@[simp] theorem trim_proxy : c.proxy (trim q₀) a₁ = c.proxy q₀ a₁ := rfl

@[simp] theorem trim_replace : c.replace (trim q₀) a₁ = c.replace q₀ a₁ := rfl

@[simp] theorem trim_load :
    trim (c.load q₀ a₁ a₂ e μ) = c.load (trim q₀) a₁ a₂ e μ := by
  unfold Machine.load
  have eq : (trim q₀).book.val = q₀.book.val := rfl
  dsimp only
  rw [eq]
  split <;> simp only [trim_attach,trim_write] <;> rfl

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
