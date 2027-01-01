import FastLDMI.Blocking.Pipe.Deck

/-! At a row, substitute the period's representative or a previously exposed prefix-only proxy. This never creates a later active row. -/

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

namespace Deck
variable {δ : Deck I X}
omit [Fintype I]

theorem Sound.choice (w : Sound A S L δ b₀) (m : i ∈ δ.H) :
    Names b₀ (δ.which b₀ i) (δ.value b₀ i) ∧
    b₀.key (δ.ord i) = b₀.key (δ.which b₀ i) ∧
    Offered b₀ δ.marked (δ.value b₀ i) (δ.proxy b₀ i) := by
  obtain ⟨v,q,n⟩ := picked (d:=δ.name) w.earlier
    (w.names.ordinary _ (w.diag.roots _ (w.diag.later m)).1).1
  exact ⟨⟨v,rfl⟩,(w.names.canonical _ (w.diag.later m)).trans q.symm,n⟩

def Earlier (δ : Deck I X) (x : I → K) (i : I) :=
  ∀ j ∈ δ.H, x j ≠ 0 → j < i

theorem Sound.before (w : Sound A S L δ b₀) (m : i ∈ δ.H) :
    Earlier δ (δ.value b₀ i) i := by
  intro j n t
  have e := (w.choice m).2.2
  cases l : δ.proxy b₀ i with
  | none =>
    have r : δ.which b₀ i = δ.ord (δ.root i) := by
      change (δ.proxy b₀ i).getD _ = _
      rw [l];rfl
    have y := w.diag.roots _ (w.diag.later m)
    have c := (w.names.ordinary _ y.1).2
    rw [value,r,c] at t
    exact lt_of_not_ge (fun q => t (w.live.upper _ _ (y.2.2.trans q)))
  | some a =>
    rw [l] at e
    exact (t (e.2 ▸ (w.earlier _ e.1).2 _ n)).elim

theorem Sound.old (w : Sound A S L δ b₀) (m : i ∈ δ.H)
    (q : Persists b₀ b₁) :
    b₁.key (δ.ord i) = b₁.key (δ.which b₀ i) :=
  q.group _ (w.names.ordinary _ (w.diag.later m)).1 _
    (w.choice m).1.1 (w.choice m).2.1

end Deck
end Memo
end
end FastLDMI.Blocking.Route.Pipe
