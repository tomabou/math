import FastLDMI.Blocking.Pipe.Gatekeeper

/-! Each nonredundant failure consumes a distinct component of the incoming-name forest. -/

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

variable {courier : Courier step} {base : I → I} {δ : Deck I X}

variable {j : Packet I X K} {z₀ z₁ z₂ : X → X}
omit [Fintype I]

def regions (z : X → X) (F : Finset X) := (F.image z).card

theorem regions_add :
    regions z₀ (insert a₁ F) + F.card ≤ regions z₀ F + (insert a₁ F).card := by
  by_cases v : a₁ ∈ F
  · rw [insert_eq_of_mem v]
  rw [card_insert_of_notMem v,regions,regions,image_insert]
  have l := card_insert_le (z₀ a₁) (F.image z₀)
  omega

theorem regions_expand :
    regions z₀ (j.names F) + F.card ≤ regions z₀ F + (j.names F).card := by
  have a := regions_add (z₀:=z₀) (F:=F) (a₁:=j.a)
  have b := regions_add (z₀:=z₀) (F:=insert j.a F) (a₁:=j.b)
  rw [Packet.names]
  omega

theorem regions_fuse (h : z₀ j.a ≠ z₀ j.b) :
    regions (fuse z₀ j.a j.b) (j.names F) + 1 ≤ regions z₀ (j.names F) := by
  have r : (j.names F).image (fuse z₀ j.a j.b) ⊆
      ((j.names F).image z₀).erase (z₀ j.b) := by
    intro i m
    obtain ⟨a,t,rfl⟩ := mem_image.mp m
    rw [fuse]
    split
    · exact mem_erase.mpr ⟨h,mem_image_of_mem _ Packet.left⟩
    next e => exact mem_erase.mpr ⟨e,mem_image_of_mem _ t⟩
  exact (Nat.add_le_add (card_le_card r) le_rfl).trans_eq
    (card_erase_add_one (mem_image_of_mem z₀ Packet.right))

theorem regions_le : regions z₀ F ≤ F.card := card_image_le

end Memo
end
end FastLDMI.Blocking.Route.Pipe
