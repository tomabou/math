import NR15.Avenue.Fund

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Avenue

open NR53 NR53.Wedge NR53.Wedge.Spin NR15.Ridge NR15.Crown NR15.Tower Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l m d t w r e o u : ℕ}
  {i j x : Fin n} {a b c : Deck F n} {π ρ σ : Fin n → ℤ} {χ : Fin n → Bool}
  {f : ℕ → ℕ} {κ : Archive F (Fin n)} {L L₁ L₂ : List (Stroke F n)} {X : List (Fin n)}
  {α : Spin.Structure (Fin n)} {p : Mouth.Scale} {g : Fin n → ℕ}

variable {v : ℕ → ℕ} {y : Deck F n} {L₃ : List (Stroke F n)}

variable {S U V : Set ℕ} {z z' : ℕ → Option ℤ} {Z : Finset ℕ} {off : ℕ → ℤ}


def extendsCut (z z' : ℕ → Option ℤ) := ∀ k, z k ≠ none → z' k = z k

theorem persist (v₀ : extendsCut z z') (g₀ : z k ≠ none) (l₀ : Height.linked κ z k) :
    Height.linked κ z' k := by
  obtain ⟨t,r,u⟩ := l₀.resolve_left g₀
  have t₀ : z t ≠ none := by
    rw [← u,Height.lower]
    cases y₀ : z k with
    | none => exact (g₀ y₀).elim
    | some => simp
  exact .inr ⟨t,r,by rw [v₀ _ g₀,v₀ _ t₀,u]⟩

theorem deposit (v₀ : extendsCut z z') (e : ∀ k ∉ Z, z' k = z k)
    (h : ∀ k ∈ Z, z k = none) (b₀ : ∀ k ∈ Z, k < κ.count) :
    score κ z + ∑ k ∈ Z, Height.tally κ z' k ≤ score κ z' := by
  have b₁ : Z ⊆ range κ.count := fun k g => mem_range.mpr (b₀ k g)
  have y : (range κ.count).filter (fun k => k ∈ Z) = Z := by
    ext k
    exact ⟨fun u => (mem_filter.mp u).2,fun u => mem_filter.mpr ⟨b₁ u,u⟩⟩
  rw [score,score,← y,sum_filter,← sum_add_distrib]
  refine sum_le_sum ?_
  intro k _
  by_cases q : k ∈ Z
  · rw [ite_eq_left q,Height.idle _ (h _ q),zero_add]
  rw [ite_eq_right q,add_zero]
  by_cases g₀ : z k = none
  · rw [Height.idle _ g₀,Height.idle _ ((e k q).trans g₀)]
  rw [Height.tally,Height.tally,e _ q]
  by_cases r₀ : Height.linked κ z k
  · rw [ite_eq_left r₀,ite_eq_left (persist v₀ g₀ r₀)]
  rw [ite_eq_right r₀];split <;> omega


end NR15.Avenue
