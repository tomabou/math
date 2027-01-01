import FastLDMI.Blocking.Pipe.Traffic

/-! Components of the names still lacking a prefix representative. Only one budget is kept for each component. -/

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

def freeKeys (c : Machine I X) (s : Tape X I K Y) (F : Finset X) :=
  (c.available s F).image s.book.key

def pieces (c : Machine I X) (s : Tape X I K Y) (F : Finset X) :=
  (freeKeys c s F).card

theorem pieces_upper : pieces c s₀ F ≤ (c.available s₀ F).card := card_image_le

omit [Fintype I] in
theorem move_keys (v : Stage s₀ s₁ n₀) (l : F ⊆ s₀.book.used) :
    pieces c s₁ F ≤ ((c.available s₁ F).image s₀.book.key).card :=
  v.progress.groups_le ((filter_subset _ _).trans l)

omit [Fintype I] in
theorem pieces_le (u : Ready A S L c okay s₀)
    (v : Stage s₀ s₁ n₀) (l : F ⊆ s₀.book.used) :
    pieces c s₁ F ≤ pieces c s₀ F :=
  (move_keys v l).trans (card_le_card (image_mono _ (v.available u l)))

omit [Fintype I] in
theorem one_more :
    pieces c s₀ (insert e F) + F.card ≤ pieces c s₀ F + (insert e F).card := by
  by_cases m : e ∈ F
  · rw [insert_eq_of_mem m]
  rw [card_insert_of_notMem m]
  have a : freeKeys c s₀ (insert e F) ⊆ insert (s₀.book.key e) (freeKeys c s₀ F) := by
    intro x n
    obtain ⟨j,t,rfl⟩ := mem_image.mp n
    obtain ⟨r,h⟩ := mem_filter.mp t
    rcases mem_insert.mp r with rfl|k
    · exact mem_insert_self _ _
    exact mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨k,h⟩))
  have b := (card_le_card a).trans (card_insert_le ..)
  unfold pieces
  omega

theorem admission (u : Ready A S L c okay s₀)
    (l : F ⊆ s₀.book.used) (t : Admissible c S L F s₀ j) :
    pieces c (j.start s₀) (j.names F) + F.card ≤
      pieces c s₀ F + (j.names F).card := by
  have a := pieces_le u (t.activate u).2.1 l
  have x := one_more (e:=j.a) (s₀:=j.start s₀) (c:=c) (F:=F)
  have y := one_more (e:=j.b) (s₀:=j.start s₀) (c:=c) (F:=insert j.a F)
  rw [Packet.names]
  omega

end Novel
end Memo
end
end FastLDMI.Blocking.Route.Pipe

