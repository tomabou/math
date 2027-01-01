import FastLDMI.Blocking.Pipe.TopPeriod

/-! The number of distinct colors on surviving rows cannot rise when the representative of a surviving class is renewed. -/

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

variable {b : Receiver X I K Y} {a a' : Arrival X I K Y}

variable {qs rs : List (Packet I X K)} {b₁ b₂ : Receiver X I K Y}
    {a₀ a₁ a₂ : Arrival X I K Y}

variable {ys zs : List (Arrival X I K Y)}

variable {ms ns : List (Mail X I K)} {idx : Y → ℕ} {win : Bool} {y₂ : Y}
    {letter : Mail X I K}

variable {sink : Sink X Y I K} {s t t' : Journal X Y I K}

variable {p : Ports X} {budget : ℕ} {a₁ a₂ : X}

variable {service : Sink X (Receiver X I K Y) I K}
    {a₀ a₁ a₂ : Arrival X I K Y}
    {src dst : Journal X (Receiver X I K Y) I K}

variable {d u : Link X I K} {cap width depth : ℕ}
    {endq : d.Queue} {hs : List (Finset I)}

variable {D₀ : Type} {stamp : ℕ → X} {v₀ v₁ v₂ : d.Queue}

variable {bid : Bid D₀ I K} {bids failed pending : List (Bid D₀ I K)}

variable {out out' : Ending D₀ d} {hit : Hit D₀ I K}

theorem renew_original (m : i ∈ T ∩ U) : φ (renew T U φ i) = φ i := by
  rw [renew,if_pos (mem_inter.mp m).1]
  exact (in_fiber.mp (at_pin (self_fiber m))).2

theorem renew_inside (m : i ∈ T ∩ U) : renew T U φ i ∈ T ∩ U := by
  rw [renew,if_pos (mem_inter.mp m).1]
  exact restrict_sub m

theorem renewed_count :
    ((T ∩ U).image (renew T U φ)).card ≤ (T.image φ).card := by
  let V := (T ∩ U).image (renew T U φ)
  have v : V ⊆ T := by
    intro i m
    obtain ⟨j,n,rfl⟩ := mem_image.mp m
    exact (mem_inter.mp (renew_inside n)).1
  have f : Set.InjOn φ V := by
    intro i m j n h
    obtain ⟨a,w,rfl⟩ := mem_image.mp m
    obtain ⟨b,t,rfl⟩ := mem_image.mp n
    rw [renew_original (φ:=φ) w,renew_original (φ:=φ) t] at h
    rw [renew,if_pos (mem_inter.mp w).1,renew,if_pos (mem_inter.mp t).1]
    exact (restrict_same w t).mpr h
  exact (card_image_iff.mpr f).ge.trans (card_le_card (image_mono _ v))

theorem renewal :
    (U.image (renew T U φ)).card ≤ (T.image φ).card + (U \ T).card := by
  have g : U ⊆ T ∩ U ∪ U \ T := by
    intro i m
    by_cases n : i ∈ T
    · exact mem_union_left _ (mem_inter.mpr ⟨n,m⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨m,n⟩)
  apply (card_le_card (image_mono (renew T U φ) g)).trans
  rw [image_union]
  exact (card_union_le ..).trans (Nat.add_le_add renewed_count card_image_le)

end Memo
end
end FastLDMI.Blocking.Route.Pipe
