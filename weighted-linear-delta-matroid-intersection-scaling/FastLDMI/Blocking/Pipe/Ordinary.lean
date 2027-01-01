import FastLDMI.Blocking.Pipe.Extend

/-! Ordinary names live for a whole period. Reading the name alone does not force a numerical column read. -/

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
omit [Fintype I]

variable {ord : I → X} {plan : Plan I K} {ans : Option (Plan I K)}

structure Tracks (A : I → I → K) (T : Finset I) (φ : I → I)
    (ord : I → X) (b : Memo X I K) : Prop where
  ordinary : ∀ i ∈ T, Names b (ord i) (A i)
  marked : ∀ i ∈ T, i ∈ b.hold (ord i)
  canonical : ∀ i ∈ T, b.key (ord i) = b.key (ord (φ i))

theorem Tracks.mono (g : Tracks A T φ ord b₀) (p : Persists b₀ b₁)
    (s : Scheme T H φ A) : Tracks A T φ ord b₁ :=
  ⟨fun i m => p.names (g.ordinary i m),
    fun i m => p.proof _ (g.ordinary i m).1 (g.marked i m),
    fun i m => p.group _ (g.ordinary i m).1 _
      (g.ordinary _ (s.roots i m).1).1 (g.canonical i m)⟩

theorem Tracks.known (h : Valid A S L b₀) (g : Tracks A T φ ord b₀)
    (s : Scheme T H φ A) (m : i ∈ T) :
    Bound A S L (b₀.hold (ord i)) (A i) (A (φ i)) :=
  h.known (g.ordinary i m) (g.ordinary _ (s.roots _ m).1) (g.canonical i m)

omit [LinearOrder I] [Field K] in
theorem Tracks.loaded (g : Tracks A T φ ord b₀) (m : i ∈ T)
    (k : b₀.key (ord i) = b₀.key a₁) : i ∈ b₀.hold a₁ := by
  rw [hold,←k]
  exact g.marked _ m

omit [LinearOrder I] [Field K] in
theorem Tracks.same (g : Tracks A T φ ord b₀)
    (m : i ∈ T) (v : j ∈ T) (e : φ i = φ j) :
    b₀.key (ord i) = b₀.key (ord j) :=
  (g.canonical _ m).trans (by rw [e];exact (g.canonical _ v).symm)

end Memo
end
end FastLDMI.Blocking.Route.Pipe
