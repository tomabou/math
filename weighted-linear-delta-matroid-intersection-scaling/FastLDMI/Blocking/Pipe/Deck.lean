import FastLDMI.Blocking.Pipe.Public

/-! Fixed data for one rank-one depth-first search. Its anchor remains a live earlier name through all recursive invocations. -/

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
omit [Fintype I]

structure Deck (I X : Type) [LinearOrder I] [LinearOrder X] where
  row : Arms.Dag.Order I
  name : Arms.Dag.Order X
  H : Finset I
  root : I → I
  ord : I → X
  marked : Finset X
  anchor : X

namespace Deck
variable {δ : Deck I X}

structure Sound (A : I → I → K) (S L : Finset I) (δ : Deck I X) (b : Memo X I K) : Prop where
  live : Guide A S L
  diag : Scheme (L \ S) δ.H δ.root A
  valid : Valid A S L b
  names : Tracks A (L \ S) δ.root δ.ord b
  earlier : Public δ.H δ.marked b
  home : δ.anchor ∈ δ.marked

theorem Sound.mono (w : Sound A S L δ b₀) (s : Persists b₀ b₁)
    (g : Valid A S L b₁) : Sound A S L δ b₁ :=
  ⟨w.live,w.diag,g,w.names.mono s w.diag,w.earlier.mono s,w.home⟩

theorem Sound.ready (w : Sound A S L δ b₀) :
    Names b₀ δ.anchor (b₀.val δ.anchor) :=
  ⟨(w.earlier _ w.home).1,rfl⟩

theorem Sound.blank (w : Sound A S L δ b₀) : Blank δ.H (b₀.val δ.anchor) :=
  (w.earlier _ w.home).2

theorem Sound.anchor (w : Sound A S L δ b₀) (s : Persists b₀ b₁) :
    b₁.val δ.anchor = b₀.val δ.anchor := (s.value _ w.ready.1).2

def proxy (δ : Deck I X) (b : Memo X I K) (i : I) :=
  find δ.name δ.marked b (δ.ord (δ.root i))

def which (δ : Deck I X) (b : Memo X I K) (i : I) :=
  select δ.name δ.marked b (δ.ord (δ.root i))

def value (δ : Deck I X) (b : Memo X I K) (i : I) :=
  b.val (δ.which b i)

end Deck

end Memo
end
end FastLDMI.Blocking.Route.Pipe
