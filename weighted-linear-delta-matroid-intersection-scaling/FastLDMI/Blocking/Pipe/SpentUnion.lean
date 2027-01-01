import FastLDMI.Blocking.Pipe.Vacancy

/-! A disjoint charge for ordinary roots and temporary names. -/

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
omit [Fintype I]

theorem card_three {J₀ J₁ J₂ J₃ : Finset X}
    (a : J₀ ⊆ J₃) (b : J₁ ⊆ J₃) (d : J₂ ⊆ J₃)
    (x : Disjoint J₀ J₁) (y : Disjoint J₀ J₂) (z : Disjoint J₁ J₂) :
    J₀.card + J₁.card + J₂.card ≤ J₃.card := by
  have v := card_le_card (union_subset (union_subset a b) d)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨y,z⟩),card_union_of_disjoint x] at v
  exact v

theorem spent_union (h : Function.Injective ord)
    (o : ∀ i ∈ U, ord i ∈ F) (v : ∀ i ∈ U, ord i ∈ G → i ∈ V)
    (d : Disjoint (U.image ord) E) (m : E ⊆ F) (n : Disjoint E G)
    (l : G ⊆ F) :
    U.card + E.card + G.card ≤ F.card + V.card := by
  let L := U \ V
  have s : L ⊆ U := sdiff_subset
  have b : L.image ord ⊆ F := image_subset_iff.mpr fun _ t => o _ (s t)
  have a : Disjoint (L.image ord) G := by
    rw [disjoint_left]
    intro j t g
    obtain ⟨k,r,rfl⟩ := mem_image.mp t
    exact (mem_sdiff.mp r).2 (v k (s r) g)
  have p := card_three b m l (d.mono_left (image_mono _ s)) a n
  rw [card_image_of_injective _ h] at p
  have q := card_le_card (show U ⊆ L ∪ V from fun i e => by
    by_cases f : i ∈ V
    · exact mem_union_right _ f
    exact mem_union_left _ (mem_sdiff.mpr ⟨e,f⟩))
  have w := q.trans (card_union_le ..)
  omega

theorem groups_insert : b₀.groups (insert a₁ F) ≤ b₀.groups F + 1 := by
  rw [groups,groups,image_insert]
  exact card_insert_le _ _

theorem groups_mono (p : F ⊆ G) : b₀.groups F ≤ b₀.groups G :=
  card_le_card (image_mono _ p)

end Memo
end
end FastLDMI.Blocking.Route.Pipe
