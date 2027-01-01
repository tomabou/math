import FastLDMI.Blocking.Pipe.Adverts

/-! Checking both labels at a single lower request, including a previously anonymous left input. -/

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
omit [Fintype I]

theorem Ledger.next (u : Ledger ord base T F Z b₀ courier y₀)
    (p : Public H Z b₀) (t : Persists b₀ b₁)
    (v : Catalog ord base T F b₁) (w : Z ⊆ G) :
    Ledger ord base T F G b₁ courier y₀ := by
  refine ⟨v,?_⟩
  intro a x e
  obtain ⟨m,n,r⟩ := u.sent _ _ e
  exact ⟨w m,((t.value _ (p _ m).1).2).trans n,r⟩

theorem Ledger.commit (s : Ledger δ.ord δ.root (L \ S) F δ.marked b₀ courier y₀)
    (w : Deck.Sound A S L δ b₀)
    (a : Eligible δ.ord δ.root (L \ S) F δ.anchor)
    (b : Exportable δ.ord (L \ S) F δ.anchor)
    (v : Adverts δ.ord (L \ S) F δ.marked b₀ tag x)
    (p : step y₀ tag δ.anchor (erase δ.H x) (b₀.val δ.anchor) y₁ q₀ R) :
    Ledger δ.ord δ.root (L \ S) F δ.marked (commit b₀ δ.anchor q₀) courier y₁ := by
  have c : Ledger δ.ord δ.root (L \ S) F δ.marked b₀ courier y₁ := by
    refine ⟨s.catalog,?_⟩
    intro d z e
    rcases courier.add p e with k|⟨rfl,rfl⟩|⟨m,rfl⟩
    · exact s.sent _ _ k
    · exact ⟨w.home,rfl,b⟩
    obtain ⟨f,g,h⟩ := v _ m
    refine ⟨f,?_,h⟩
    funext i
    by_cases t : i ∈ δ.H
    · exact ((w.earlier _ f).2 i t).trans (if_pos t).symm
    exact (congrFun g i).trans (if_neg t).symm
  exact c.next w.earlier commits (s.catalog.commit w.ready.1 a) Subset.rfl

theorem Eligible.root (a : StrictAnti ord)
    (r : Scheme T H base A) (n : i ∈ T) (p : ord (base i) ∈ F) :
    Eligible ord base T F (ord (base i)) := by
  intro j _ f
  rw [a.injective f,(r.roots _ n).2.1]
  exact p

end Memo
end
end FastLDMI.Blocking.Route.Pipe
