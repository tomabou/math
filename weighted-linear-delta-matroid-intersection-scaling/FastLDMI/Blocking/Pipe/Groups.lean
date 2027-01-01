import FastLDMI.Blocking.Pipe.Terminate

/-! Monotonicity of the number of distinct active group identifiers. The finite image is used only as a proof potential. -/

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
omit [Fintype I]
variable {F G : Finset X}

def groups (b : Memo X I K) (F : Finset X) := (F.image b.key).card

theorem groups_le : b₀.groups F ≤ F.card := card_image_le

theorem Persists.groups_le (p : Persists b₀ b₁) (l : F ⊆ b₀.used) :
    b₁.groups F ≤ b₀.groups F := by
  classical
  let f := fun a : X =>
    if h : a ∈ F.image b₀.key then b₁.key (mem_image.mp h).choose else a
  apply card_le_card_of_surjOn f
  intro i n
  obtain ⟨j,m,rfl⟩ := mem_image.mp n
  have h := mem_image_of_mem b₀.key m
  refine ⟨_,h,?_⟩
  rw [show f (b₀.key j) = b₁.key (mem_image.mp h).choose from dif_pos h]
  obtain ⟨v,e⟩ := (mem_image.mp h).choose_spec
  exact p.group _ (l v) _ (l m) e

theorem groups_drop (u : b₀.key a₁ ∈ F.image b₀.key) (v : a₂ ∈ F)
    (d : b₀.key a₁ ≠ b₀.key a₂) :
    (b₀.link a₁ a₂ U).groups F + 1 ≤ b₀.groups F := by
  have s : F.image (b₀.link a₁ a₂ U).key ⊆
      (F.image b₀.key).erase (b₀.key a₂) := by
    intro i n
    obtain ⟨j,m,rfl⟩ := mem_image.mp n
    apply mem_erase.mpr
    by_cases e : b₀.key j = b₀.key a₂
    · rw [hit.mpr (.inr e)]
      exact ⟨d,u⟩
    simp only [link,if_neg e]
    exact ⟨e,mem_image_of_mem _ m⟩
  have q := card_le_card s
  have r := card_erase_add_one (mem_image_of_mem b₀.key v)
  unfold groups
  omega

end Memo
end
end FastLDMI.Blocking.Route.Pipe
