import FastLDMI.Blocking.Pipe.ParentCost

/-! Truncating a scheduled tree to the pivots actually billed. Large untouched branches cost no credits. -/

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

theorem all_splits (t : Lane.Tree I) : t.visited.card ≤ t.splits := by
  induction t with
  | leaf => simp [Lane.Tree.visited,Lane.Tree.splits]
  | @fork i u v l r =>
    rw [Lane.Tree.visited,Lane.Tree.splits]
    have a := card_insert_le i (u.visited ∪ v.visited)
    have b := card_union_le u.visited v.visited
    omega

def visible (t : Lane.Tree I) (R : Finset I) := t.visited ∩ R
def part (t : Lane.Tree I) (R : Finset I) := 4 * (visible t R).card + 2

theorem part_pos : 2 ≤ part t₀ R := Nat.le_add_left ..

theorem part_le : part t₀ R ≤ units t₀ :=
  Nat.add_le_add (Nat.mul_le_mul_left _ ((card_le_card inter_subset_left).trans (all_splits _)))
    le_rfl

theorem part_sub (v : U ⊆ V) : part t₀ U ≤ part t₀ V :=
  Nat.add_le_add (Nat.mul_le_mul_left _ (card_le_card (inter_subset_inter Subset.rfl v))) le_rfl

theorem part_eq (w : t₀.visited ⊆ R) (q : (t₀.visited.image φ).card = t₀.splits) :
    part t₀ R = units t₀ := by
  have p : t₀.visited.card = t₀.splits := le_antisymm (all_splits _) (q ▸ card_image_le)
  rw [part,visible,inter_eq_left.mpr w,p,units]

theorem part_cap (q : (t₀.visited.image φ).card = t₀.splits)
    (h : Function.Injective c.ord) (u : Rich c φ s₀ F R)
    (t : t₀.visited ⊆ c.H) :
    part t₀ R ≤ 4 * F.card + 2 := by
  have p : (t₀.visited.image φ).card = t₀.visited.card :=
    le_antisymm card_image_le ((all_splits t₀).trans_eq q.symm)
  have i := card_image_iff.mp p
  have j : Set.InjOn φ (visible t₀ R) := i.mono (fun _ m => (mem_inter.mp m).1)
  rw [part,←card_image_iff.mpr j,←card_image_of_injective _ h]
  refine Nat.add_le_add (Nat.mul_le_mul_left _ (card_le_card ?_)) le_rfl
  intro a x
  obtain ⟨b,y,rfl⟩ := mem_image.mp x
  obtain ⟨i,w,rfl⟩ := mem_image.mp y
  exact (u.cover _ (mem_inter.mp w).2 (t (mem_inter.mp w).1)).2

end Memo
end
end FastLDMI.Blocking.Route.Pipe
