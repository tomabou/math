import FastLDMI.Blocking.Pipe.Visible

/-! Disjoint children and a charged split suffice for an interrupted comparison. -/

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

theorem separated (e : t₀ = .fork k t₁ t₂)
    (q : (t₀.visited.image φ).card = t₀.splits) :
    k ∉ t₁.visited ∪ t₂.visited ∧ Disjoint t₁.visited t₂.visited := by
  subst t₀
  have z := card_image_le (f:=φ) (s:=(Lane.Tree.fork k t₁ t₂).visited)
  rw [q,Lane.Tree.visited,Lane.Tree.splits] at z
  have l := all_splits t₁
  have r := all_splits t₂
  have a := card_insert_le k (t₁.visited ∪ t₂.visited)
  have b := card_union_le t₁.visited t₂.visited
  refine ⟨?_,?_⟩
  · intro v
    rw [insert_eq_of_mem v] at z
    omega
  exact card_union_eq_card_add_card.mp (by omega)

theorem part_both (e : t₀ = .fork k t₁ t₂)
    (q : (t₀.visited.image φ).card = t₀.splits)
    (i : k ∈ R) (l : U ⊆ R) (r : V ⊆ R) :
    part t₁ U + part t₂ V + 2 ≤ part t₀ R := by
  obtain ⟨h,d⟩ := separated e q
  have a : visible t₁ U ∪ visible t₂ V ⊆ t₁.visited ∪ t₂.visited :=
    union_subset_union inter_subset_left inter_subset_left
  have z : insert k (visible t₁ U ∪ visible t₂ V) ⊆ visible t₀ R := by
    change _ ⊆ t₀.visited ∩ R
    rw [e,Lane.Tree.visited]
    exact subset_inter (insert_subset_insert _ a)
      (insert_subset i (union_subset (inter_subset_right.trans l) (inter_subset_right.trans r)))
  have c := card_le_card z
  have m : Disjoint (visible t₁ U) (visible t₂ V) := d.mono inter_subset_left inter_subset_left
  rw [card_insert_of_notMem (fun t => h (a t)),card_union_of_disjoint m] at c
  unfold part
  omega

theorem part_left (e : t₀ = .fork k t₁ t₂)
    (q : (t₀.visited.image φ).card = t₀.splits)
    (i : k ∈ R) (l : U ⊆ R) :
    part t₁ U + 1 ≤ part t₀ R := by
  have d := part_both e q i l (empty_subset _)
  omega

end Memo
end
end FastLDMI.Blocking.Route.Pipe
