import FastLDMI.Blocking.Pipe.Scan

/-! All rows paid by a recursive query precede its caller's active pivot. -/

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

def Limited (δ : Deck I X) (L : Finset I) (x : I → K) (R : Finset I) :=
  R ⊆ L ∧ ∀ i ∈ δ.H, Earlier δ x i → Arms.Dag.Top R i

theorem Limited.low (w : Sound A S L δ b₀) (n : R ⊆ L \ δ.H) :
    Limited δ L x R := by
  refine ⟨n.trans sdiff_subset,?_⟩
  intro i m _ j v
  obtain ⟨u,b⟩ := mem_sdiff.mp (n v)
  exact lt_of_not_ge fun e => b (prior w.live w.diag m u e)

theorem Limited.extend (w : Sound A S L δ b₀) (m : i ∈ δ.H) (f : x i ≠ 0)
    (t : Limited δ L (δ.value b₀ i) R) :
    Limited δ L x (insert i R) := by
  refine ⟨insert_subset (mem_sdiff.mp (w.diag.later m)).1 t.1,?_⟩
  intro j v y k l
  have u := y _ m f
  rcases mem_insert.mp l with rfl|q
  · exact u
  exact (t.2 i m (w.before m) _ q).trans u

theorem Limited.union (n : Limited δ L x R) (m : Limited δ L x U) :
    Limited δ L x (R ∪ U) := by
  refine ⟨union_subset n.1 m.1,?_⟩
  intro i v y j t
  exact (mem_union.mp t).elim (n.2 _ v y j) (m.2 _ v y j)

theorem Limited.front (w : Sound A S L δ b₀) (m : i ∈ δ.H) (f : x i ≠ 0)
    (t : Limited δ L (δ.value b₀ i) R) (u : Limited δ L x U) :
    Limited δ L x (insert i (R ∪ U)) := by
  rw [←insert_union]
  exact (t.extend w m f).union u

end Deck
end Memo
end
end FastLDMI.Blocking.Route.Pipe
