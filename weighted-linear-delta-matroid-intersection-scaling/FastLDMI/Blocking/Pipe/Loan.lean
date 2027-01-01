import FastLDMI.Blocking.Pipe.FlatCost

/-! A temporary label substitutes for one available ordinary name until the caller regains control. -/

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

def loan (F : Finset X) (a e : X) := insert e (F.erase a)

theorem loan_mem : e ∈ loan F a₁ e := mem_insert_self _ _

theorem lend (l : a₂ ∈ F) (p : a₂ ≠ a₁) : a₂ ∈ loan F a₁ e :=
  mem_insert_of_mem (mem_erase.mpr ⟨p,l⟩)

theorem loan_own (u : F ⊆ s₀.book.used) :
    loan F a₁ e ⊆ (s₀.write e μ x false).book.used :=
  insert_subset_insert e ((erase_subset ..).trans u)

theorem loan_width (a : a₁ ∈ F) (n : e ∉ F) : (loan F a₁ e).card = F.card := by
  rw [loan,card_insert_of_notMem (fun h => n (mem_erase.mp h).2),card_erase_add_one a]

theorem Machine.available_insert :
    (c.available s₀ (insert e F)).card ≤ (c.available s₀ F).card + 1 := by
  refine (card_le_card (show c.available s₀ (insert e F) ⊆
    insert e (c.available s₀ F) from ?_)).trans (card_insert_le _ _)
  intro a l
  obtain ⟨w,z⟩ := mem_filter.mp l
  rcases mem_insert.mp w with rfl|w
  · exact mem_insert_self _ _
  exact mem_insert_of_mem (mem_filter.mpr ⟨w,z⟩)

theorem Machine.available_hit (n : e ∉ F) (f : c.proxy s₀ e = none) :
    (c.available s₀ (insert e F)).card = (c.available s₀ F).card + 1 := by
  rw [available,filter_insert,if_pos f,card_insert_of_notMem (fun h => n (mem_filter.mp h).1)]
  rfl

end Memo
end
end FastLDMI.Blocking.Route.Pipe
