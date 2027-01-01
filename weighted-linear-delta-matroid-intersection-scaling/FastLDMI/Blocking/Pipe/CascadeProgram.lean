import FastLDMI.Blocking.Pipe.Sockets

/-! The hierarchical comparison program is determined by the source rows, row partition and initial palette. -/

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

variable {F G E B₀ : Finset X} {m : Y → ℕ} {n₀ n₁ : ℕ}

variable {courier : Courier step} {base : I → I} {δ : Deck I X}

variable {j : Packet I X K} {z₀ z₁ z₂ : X → X}

variable {b : Receiver X I K Y} {a a' : Arrival X I K Y}

variable {qs rs : List (Packet I X K)} {b₁ b₂ : Receiver X I K Y}
    {a₀ a₁ a₂ : Arrival X I K Y}

variable {ys zs : List (Arrival X I K Y)}

variable {ms ns : List (Mail X I K)} {idx : Y → ℕ} {win : Bool} {y₂ : Y}
    {letter : Mail X I K}

variable {sink : Sink X Y I K} {s t t' : Journal X Y I K}

variable {p : Ports X} {budget : ℕ} {a₁ a₂ : X}

variable {service : Sink X (Receiver X I K Y) I K}
    {a₀ a₁ a₂ : Arrival X I K Y}
    {src dst : Journal X (Receiver X I K Y) I K}

variable {d u : Link X I K} {cap width depth : ℕ}
    {endq : d.Queue} {hs : List (Finset I)}

def cascade (A : I → I → K) (S : Finset I) (c : Machine I X)
    (μ : List X) (p : Ports X) : Finset I → List (Finset I) → Link X I K
  | _, [] => .bottom c.row S
  | L, H :: hs => (cascade A S c μ p (L \ H) hs).push A S L (c.slab H) μ p

theorem Chopped.head (p : Chopped T (H :: hs)) :
    FinalSlab T H ∧ Chopped (T \ H) hs := by
  cases p with
  | cons k w => exact ⟨k,w⟩

theorem cascade_valid (s : Sockets c μ p cap) (h : Guide A S L)
    (v : Palette A S L c.base) (a : Chopped (L \ S) hs) :
    Cascade A S c μ p cap L hs (cascade A S c μ p L hs) := by
  induction hs generalizing L with
  | nil =>
    have m : L ⊆ S := sdiff_eq_empty_iff_subset.mp (by
      generalize e : L \ S = T at a ⊢
      cases a;rfl)
    obtain rfl := Subset.antisymm m h.subset
    exact .bottom h
  | cons H hs ih =>
    obtain ⟨k,w⟩ := a.head
    have l := s.seed h v k
    have g := (earlier h (k.scheme h v)).shrink h
    have t : Chopped ((L \ H) \ S) hs := by rw [earlier_rows];exact w
    exact .push l (s.wires.restrict (subset_univ _))
        (ih g (PaletteStable h v (k.scheme h v)) t)

end Memo
end
end FastLDMI.Blocking.Route.Pipe
