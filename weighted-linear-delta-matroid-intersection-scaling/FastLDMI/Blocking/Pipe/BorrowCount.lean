import FastLDMI.Blocking.Pipe.Loan

/-! Replacing an available name by a fresh one does not increase the number of available names. -/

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

theorem borrow_free (u : Ready A S L c okay s₀) (v : Stage s₀ s₁ n₀)
    (l : F ⊆ s₀.book.used) (a : a₁ ∈ F) (p : c.proxy s₀ a₁ = none) :
    (c.available s₁ (loan F a₁ e)).card ≤ (c.available s₀ F).card := by
  have s := v.available u ((erase_subset a₁ F).trans l)
  have b := Machine.available_hit (notMem_erase a₁ F) p
  rw [insert_erase a] at b
  rw [b]
  exact (Machine.available_insert).trans (Nat.add_le_add (card_le_card s) le_rfl)

theorem borrow_fuel (u : Ready A S L c okay s₀) (v : Stage s₀ s₁ n₀)
    (l : F ⊆ s₀.book.used) (a : a₁ ∈ F) (p : c.proxy s₀ a₁ = none) :
    c.fuel s₁ (loan F a₁ e) ≤ c.fuel s₀ F + 1 := by
  have j := (groups_mono (erase_subset a₁ F)).trans (v.progress.groups_le l)
  rw [Machine.fuel,Machine.fuel,add_assoc]
  exact Nat.add_le_add (borrow_free u v l a p)
    (groups_insert.trans (Nat.add_le_add j le_rfl))

theorem return_groups (z : s₀.book.key e = s₀.book.key a₁) :
    s₀.book.groups F ≤ s₀.book.groups (loan F a₁ e) := by
  refine card_le_card (image_subset_iff.mpr ?_)
  intro a v
  by_cases t : a = a₁
  · rw [t,←z]
    exact mem_image_of_mem _ loan_mem
  exact mem_image_of_mem _ (lend v t)

theorem return_free (v : a₁ ∈ F) (n : e ∉ F) (z : s₀.book.key e = s₀.book.key a₁) :
    (c.available s₀ F).card ≤ (c.available s₀ (loan F a₁ e)).card := by
  by_cases p : c.proxy s₀ a₁ = none
  · have f : c.proxy s₀ e = none := by
      rw [Machine.unclaimed,z]
      exact Machine.unclaimed.mp p
    have b := Machine.available_hit (notMem_erase a₁ F) p
    rw [insert_erase v] at b
    rw [b,loan,Machine.available_hit (fun t => n (mem_erase.mp t).2) f]
  refine card_le_card ?_
  intro a r
  obtain ⟨b,d⟩ := mem_filter.mp r
  have l : a ≠ a₁ := fun j => p (j ▸ d)
  exact mem_filter.mpr ⟨lend b l,d⟩

end Memo
end
end FastLDMI.Blocking.Route.Pipe
