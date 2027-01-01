import FastLDMI.Blocking.Pipe.Ports

/-! The explicit incoming renaming preserves sharing and separates private serials. -/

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
omit [Fintype I]

theorem public_sub (h : e ∈ (T \ c.H).image c.ord) : e ∈ T.image c.ord :=
  image_mono _ sdiff_subset h

theorem Wiring.injective (w : Wiring c T μ budget p)
    (u : transmitted c T μ a₁) (v : transmitted c T μ a₂)
    (e : p.rename c T a₁ = p.rename c T a₂) : a₁ = a₂ := by
  unfold Ports.rename at e
  split at e
  · next h =>
    split at e
    · exact e
    exact ((w.left _ v).1 (e ▸ public_sub h)).elim
  split at e
  · next h => exact ((w.left _ u).1 (e.symm ▸ public_sub h)).elim
  exact w.tags _ _ u v e

theorem Wiring.disjoint (w : Wiring c T μ budget p)
    (u : transmitted c T μ e) (v : n₀ < budget) : p.rename c T e ≠ p.serial n₀ := by
  intro h
  unfold Ports.rename at h
  split at h
  · next a => exact (w.right _ v).1 (h ▸ public_sub a)
  exact w.separate _ u _ v h

theorem Wiring.out (w : Wiring c T μ budget p) (v : c.H ⊆ T)
    (u : TerminalSlot c T μ e) : Outside c e :=
  fun i m z => u.1 (mem_image.mpr ⟨i,v m,z⟩)

theorem Wiring.shared (w : Wiring c T μ budget p)
    (v : c.H ⊆ T) (u : transmitted c T μ e) : Outside c (p.rename c T e) := by
  unfold Ports.rename
  split
  · next m =>
    intro i h z
    obtain ⟨j,l,t⟩ := mem_image.mp m
    obtain rfl := w.order.injective (t.trans z.symm)
    exact (mem_sdiff.mp l).2 h
  exact w.out v (w.left _ u)

end Memo
end
end FastLDMI.Blocking.Route.Pipe
