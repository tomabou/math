import FastLDMI.Blocking.Pipe.Scalar.Backward

/-! The suffix theorem for a reverse-lexicographic optimal pivot gives the precise backwardness hypothesis used by the cursor transfer. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

open Activation Pointer
namespace Mosaic
variable {N ℓ steps group width height : ℕ}
  {i' j' : Fin N} {row col : Fin n} {lane : Fin ℓ}
  {P R S T H Z : Finset (Fin N)}
  {M : Table N K} {p q χ : CursorMap n}

variable {l : Layout n ℓ N} {D : Finset (Fin ℓ)}

variable {M₁ D₀ : Table N K} {L U : Finset (Fin N)} {a₀ a₁ : Fin N → K}

theorem backward_of_later
    (d : Route.Dual M S U a₀ a₁ D₀) (v : U ⊆ R) (z : T ⊆ R)
    (h : ∀ i ∈ T, Route.Later D₀ U i)
    (g : ∀ i ∈ T, M₁ j' i = D₀ i ⬝ᵥ M j') : Backward M M₁ R T j' := by
  intro i e m
  by_contra a
  refine m ((g i e).trans ((h i e).suffix d ?_))
  intro k t b
  have y : k ∈ R := by
    rcases mem_insert.mp t with rfl|t
    · exact z e
    exact v t
  by_contra n
  exact a ⟨k,y,b,n⟩

theorem backward_of_best
    (b : Best M S L U a₀ a₁) (d : Route.Dual M S U a₀ a₁ D₀) (o : Tri M)
    (v : U ⊆ R) (z : T ⊆ R)
    (h : ∀ i ∈ T, Live M D₀ S L U i)
    (g : ∀ i ∈ T, M₁ j' i = D₀ i ⬝ᵥ M j') : Backward M M₁ R T j' :=
  backward_of_later d v z (fun i e => (h _ e).later b d o) g

end Mosaic

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
