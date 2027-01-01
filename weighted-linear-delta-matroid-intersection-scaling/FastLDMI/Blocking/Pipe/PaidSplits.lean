import FastLDMI.Blocking.Pipe.LocalSplits

/-! The interrupted winning expansion uses only activated roots in the current slab and one incoming split. -/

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

theorem part_local (g : Scheme T c.H φ A)
    (p : Lane.Ask o T c.H φ A x y t₀ U) (u : Rich c φ s₀ F R) :
    part t₀ R ≤ 6 + 4 * (localNames c T F φ).card := by
  have h := p.distinct g
  have d : (t₀.visited.image φ).card = t₀.visited.card :=
    le_antisymm card_image_le ((all_splits t₀).trans_eq h.symm)
  have i : Set.InjOn φ (visible t₀ R) :=
    (card_image_iff.mp d).mono fun _ v => (mem_inter.mp v).1
  have l := card_sdiff_add_card_inter ((visible t₀ R).image φ) c.H
  have t : ((visible t₀ R).image φ \ c.H).card ≤ 1 :=
    (card_le_card (sdiff_subset_sdiff (image_mono φ inter_subset_left)
      Subset.rfl)).trans (ask_early g p)
  have v : (visible t₀ R).image φ ∩ c.H ⊆ localNames c T F φ := by
    intro j m
    obtain ⟨a,y⟩ := mem_inter.mp m
    obtain ⟨k,f,rfl⟩ := mem_image.mp a
    obtain ⟨r,z⟩ := mem_inter.mp f
    have w := p.here g r
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨mem_image_of_mem _ (g.later w),y⟩,
      (u.cover _ z w).2⟩
  have b := card_le_card v
  rw [part,←card_image_iff.mpr i]
  omega

theorem Receive.actual (u : Receptive A S L c okay b)
    (t : Traced c (L \ S) F courier b)
    (v : Admissible c S L F b.tape j) (a₀ : Receive A S L c step b j a)
    (r : Required c F a.paid) :
    a.retained ≤ 6 * a.active + held b c (L \ S) F := by
  cases a₀ with
  | skip => exact Nat.zero_le _
  | @call tr p h q y =>
    have l := v.supply (t₀:=tr) (R:=p.paid) u t r
    have d := part_local u.context.scheme q l.toRich
    rw [v.local u] at d
    exact d

end Memo
end
end FastLDMI.Blocking.Route.Pipe
