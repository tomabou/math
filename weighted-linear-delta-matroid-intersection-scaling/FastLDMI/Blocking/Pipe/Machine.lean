import FastLDMI.Blocking.Pipe.RoofReturn

/-! Local state and ordered supply of inactive auxiliary names for one stage of the pipeline. -/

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

structure Machine (I X : Type) [LinearOrder I] [LinearOrder X] where
  row : Arms.Dag.Order I
  slot : Arms.Dag.Order X
  H : Finset I
  base : I → I
  ord : I → X

structure Tape (X I K Y : Type) where
  book : Memo X I K
  listed : Finset X
  child : Y
  spare : List X

variable {c : Machine I X} {s₀ s₁ s₂ : Tape X I K Y}

def Machine.deck (c : Machine I X) (s : Tape X I K Y) (a : X) : Deck I X :=
  ⟨c.row,c.slot,c.H,c.base,c.ord,s.listed,a⟩

structure Ready (A : I → I → K) (S L : Finset I) (c : Machine I X)
    (okay : Y → Prop) (s : Tape X I K Y) : Prop where
  guide : Guide A S L
  diag : Scheme (L \ S) c.H c.base A
  valid : Valid A S L s.book
  tracks : Tracks A (L \ S) c.base c.ord s.book
  known : Public c.H s.listed s.book
  shared : ∀ i ∈ (L \ S) \ c.H, c.ord i ∈ s.listed
  free : ∀ a ∈ s.spare, a ∉ s.book.used
  disjoint : s.spare.Nodup
  good : okay s.child

structure Stage (s t : Tape X I K Y) (cost : ℕ) : Prop where
  progress : Persists s.book t.book
  listed : s.listed ⊆ t.listed
  space : s.spare.length ≤ t.spare.length + cost

omit [Fintype I]

theorem Ready.deck (u : Ready A S L c okay s₀) (m : a₁ ∈ s₀.listed) :
    Deck.Sound A S L (c.deck s₀ a₁) s₀.book :=
  ⟨u.guide,u.diag,u.valid,u.tracks,u.known,m⟩

theorem Ready.spare (u : Ready A S L c okay s₀) (e : s₀.spare = a₁ :: μ) :
    a₁ ∉ s₀.book.used := u.free _ (by rw [e];simp)

theorem Stage.chain (u : Stage s₀ s₁ c₀) (v : Stage s₁ s₂ c₁) :
    Stage s₀ s₂ (c₀ + c₁) := by
  refine ⟨u.progress.chain v.progress,u.listed.trans v.listed,?_⟩
  have l := u.space
  have r := v.space
  omega

end Memo
end
end FastLDMI.Blocking.Route.Pipe
