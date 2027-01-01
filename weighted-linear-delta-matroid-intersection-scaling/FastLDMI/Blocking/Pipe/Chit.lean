import FastLDMI.Blocking.Pipe.PrintPrefix

/-! Preorder tags for the two interfaces of each slab. A receiver can decide whether to bypass a job before reading its first split tag. -/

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

inductive Chit (I X K : Type) where
  | item (j : Packet I X K) (fresh : Bool)
  | leaf
  | fork (k : I)

variable {zs : List (Chit I X K)}
def toll (φ : I → I) : Chit I X K → Option I
  | .fork k => some (φ k)
  | _ => none

def word (X K : Type) : Lane.Tree I → List (Chit I X K)
  | .leaf => [.leaf]
  | .fork k a b => .fork k :: word X K a ++ word X K b

theorem word_length :
    (word X K tree).length = 2*tree.splits+1 := by
  induction tree with
  | leaf => rfl
  | fork _ _ _ l r =>
    simp only [word,Lane.Tree.splits,List.length_append,List.length_cons,l,r]
    omega

theorem word_toll : demands (toll φ) (word X K tree) = tree.visited.image φ := by
  induction tree with
  | leaf => simp [word,Lane.Tree.visited,demands,toll]
  | fork _ _ _ l r =>
    simp only [word,Lane.Tree.visited,image_insert,image_union,ink_columns,
      demands_append,l,r,Pulse.bill,ink,toll]
    simp

@[simp] theorem item_free (j : Packet I X K) (w : Bool) (φ : I → I)
    (zs : List (Chit I X K)) :
    demands (toll φ) (.item j w::zs) = demands (toll φ) zs := by
  simp [demands,toll]

theorem fork_toll (k : I) (φ : I → I) (zs : List (Chit I X K)) :
    demands (toll φ) (.fork k::zs) = insert (φ k) (demands (toll φ) zs) := by
  simp [demands,toll]

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
