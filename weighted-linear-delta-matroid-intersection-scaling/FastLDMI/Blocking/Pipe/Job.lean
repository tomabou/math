import FastLDMI.Blocking.Pipe.ConfirmReply

/-! The replay of one suffix lane receives no stored mask from the lower stage. Its provisional aggregate can be recovered from the pivot tree and the current palette. -/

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

structure Context (A : I → I → K) (S L : Finset I) (c : Machine I X)
    (φ ψ : I → I) : Prop where
  scheme : Scheme (L \ S) c.H φ A
  truth : Palette A S L ψ
  shadow : Shadows (L \ S) φ ψ

structure Job (I X K : Type) where
  lane : Lane I K
  name : X
  left : Finset I
  right : Finset I
  tree : Lane.Tree I

variable [DecidableEq K] {j₀ j₁ : Job I X K}

def Job.peer (j : Job I X K) (c : Machine I X) := c.ord j.lane.j
def Job.result (j : Job I X K) (T : Finset I) (φ : I → I) :=
  j.lane.Seats ∪ cluster T φ j.tree.visited

def units (t : Lane.Tree I) := 4*t.splits + 2

structure Admitted (A : I → I → K) (S L : Finset I) (c : Machine I X)
    (φ : I → I) (s : Tape X I K Y) (j : Job I X K) : Prop where
  lane : Lane.Valid (L \ S) c.H φ j.lane
  name : Names s.book j.name j.lane.x
  align : Lane.Align A S L j.lane j.left j.right
  route : Lane.Search c.row (L \ S) c.H φ A j.lane j.tree (j.result (L \ S) φ)

def Issued (A : I → I → K) (S L : Finset I) (c : Machine I X)
    (okay : Y → Prop) (φ : I → I) (s : Tape X I K Y) (j : Job I X K)
    (p : Notice X I K Y) :=
  Report A S L c okay s j.name (j.peer c) j.lane.x (A j.lane.j)
    (j.result (L \ S) φ) (units j.tree) p

theorem Admitted.peer (u : Ready A S L c okay s₀) (j : Admitted A S L c φ s₀ j₀) :
    Names s₀.book (j₀.peer c) (A j₀.lane.j) :=
  u.tracks.ordinary _ j.lane.mem

end Memo
end
end FastLDMI.Blocking.Route.Pipe
