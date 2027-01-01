import FastLDMI.Blocking.Pipe.Tier.NovelDebits

/-! A previously fused pair adds at most one component. It adds nothing if a name was already seen. -/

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

theorem tied_more (e : s₀.book.key j.a = s₀.book.key j.b) :
    pieces c s₀ (j.names F) ≤ pieces c s₀ F + 1 := by
  apply le_trans _ (card_insert_le (s₀.book.key j.b) (freeKeys c s₀ F))
  apply card_le_card
  intro x n
  obtain ⟨y,t,rfl⟩ := mem_image.mp n
  obtain ⟨m,q⟩ := mem_filter.mp t
  rcases mem_insert.mp m with rfl|f
  · exact mem_insert_self ..
  rcases mem_insert.mp f with rfl|f
  · exact mem_insert.mpr (.inl e)
  exact mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨f,q⟩))

theorem tied_cost (e : s₀.book.key j.a = s₀.book.key j.b) :
    pieces c s₀ (j.names F) ≤ pieces c s₀ F + first F j := by
  unfold first
  split
  · exact tied_more e
  next n =>
    apply card_le_card
    intro x k
    obtain ⟨y,t,rfl⟩ := mem_image.mp k
    obtain ⟨m,q⟩ := mem_filter.mp t
    have a : s₀.book.key y = s₀.book.key j.b ∨ y ∈ F := by
      rcases mem_insert.mp m with rfl|f
      · exact .inl rfl
      rcases mem_insert.mp f with rfl|f
      · exact .inl e
      exact .inr f
    rcases a with a|w
    · have b := (absent_iff a).mp q
      rw [a]
      by_cases r : j.b ∈ F
      · exact mem_image_of_mem _ (mem_filter.mpr ⟨r,b⟩)
      exact mem_image.mpr ⟨_,mem_filter.mpr ⟨by by_contra f; exact n ⟨f,r⟩,
        (absent_iff e).mpr b⟩,e⟩
    exact mem_image_of_mem _ (mem_filter.mpr ⟨w,q⟩)

theorem tied_closed (x : c.proxy s₀ j.a ≠ none) (y : c.proxy s₀ j.b ≠ none) :
    pieces c s₀ (j.names F) ≤ pieces c s₀ F := by
  unfold pieces freeKeys
  apply card_le_card (image_mono _ ?_)
  intro a t
  obtain ⟨p,q⟩ := mem_filter.mp t
  rcases mem_insert.mp p with rfl|p
  · exact (y q).elim
  rcases mem_insert.mp p with rfl|p
  · exact (x q).elim
  exact mem_filter.mpr ⟨p,q⟩

theorem first_size :
    first F j + F.card ≤ (j.names F).card := by
  unfold first
  split
  · next n =>
      rw [Nat.add_comm,←card_insert_of_notMem n.1]
      exact card_le_card (subset_insert ..)
  rw [zero_add]
  exact card_le_card Packet.enlarges

end Novel
end Memo
end
end FastLDMI.Blocking.Route.Pipe

