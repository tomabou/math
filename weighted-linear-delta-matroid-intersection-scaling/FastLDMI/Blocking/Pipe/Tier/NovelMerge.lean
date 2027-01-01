import FastLDMI.Blocking.Pipe.Tier.NovelClosed

/-! Merging two previously free classes releases at least one component token, even if neither class obtains a representative. -/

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


namespace Novel
variable {O P₀ Z₀ : Finset X} {w₀ w₁ : ℕ}

omit [Fintype I]

theorem merged (u : Ready A S L c okay s₀) (v : Stage s₀ s₁ n₀)
    (l : F ⊆ s₀.book.used) (m : a₁ ∈ F) (n : a₂ ∈ F)
    (p : Clean c s₀ a₁ a₂) (e : s₁.book.key a₁ = s₁.book.key a₂) :
    pieces c s₁ F + 1 ≤ pieces c s₀ F := by
  classical
  let Y := c.available s₀ F
  let Z := Y.image s₀.book.key
  have h : a₁ ∈ Y := mem_filter.mpr ⟨m,p.2.1⟩
  have g : a₂ ∈ Y := mem_filter.mpr ⟨n,p.2.2⟩
  let f := fun a : X =>
    if h : a ∈ Y.image s₀.book.key then s₁.book.key (mem_image.mp h).choose else a
  have y : ∀ i ∈ Y, f (s₀.book.key i) = s₁.book.key i := by
    intro i t
    have z := mem_image_of_mem s₀.book.key t
    unfold f
    rw [dif_pos z]
    obtain ⟨a,r⟩ := (mem_image.mp z).choose_spec
    exact v.progress.group _ (l (mem_filter.mp a).1) _ (l (mem_filter.mp t).1) r
  have w : pieces c s₁ F ≤ (Z.erase (s₀.book.key a₂)).card := by
    apply card_le_card_of_surjOn f
    intro x t
    obtain ⟨i,r,rfl⟩ := mem_image.mp t
    have k := v.available u l r
    by_cases d : s₀.book.key i = s₀.book.key a₂
    · have t := v.progress.group _ (l (mem_filter.mp k).1) _ (l n) d
      exact ⟨_,mem_erase.mpr ⟨p.1,mem_image_of_mem _ h⟩,(y _ h).trans (e.trans t.symm)⟩
    exact ⟨_,mem_erase.mpr ⟨d,mem_image_of_mem _ k⟩,y _ k⟩
  exact (Nat.add_le_add_right w 1).trans_eq (card_erase_add_one (mem_image_of_mem _ g))

theorem absent_iff (e : s₁.book.key a₁ = s₁.book.key a₂) :
    c.proxy s₁ a₁ = none ↔ c.proxy s₁ a₂ = none := by
  rw [Machine.unclaimed,Machine.unclaimed,e]

end Novel
end Memo
end
end FastLDMI.Blocking.Route.Pipe

