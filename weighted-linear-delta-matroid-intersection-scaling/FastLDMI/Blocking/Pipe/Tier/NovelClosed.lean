import FastLDMI.Blocking.Pipe.Tier.NovelClasses

/-! Distinct keys that obtain representatives permanently lose their component tokens. -/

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

theorem released (v : Stage s₀ s₁ n₀) (l : F ⊆ s₀.book.used)
    (n : a₁ ∈ F) (d : c.proxy s₁ a₁ ≠ none) :
    s₀.book.key a₁ ∉ (c.available s₁ F).image s₀.book.key := by
  intro t
  obtain ⟨j,t,e⟩ := mem_image.mp t
  obtain ⟨b,g⟩ := free_iff.mp t
  have w := v.progress.group _ (l b) _ (l n) e
  exact d (Machine.unclaimed.mpr (fun i q => w ▸ g i q))

theorem one_closed (u : Ready A S L c okay s₀) (v : Stage s₀ s₁ n₀)
    (l : F ⊆ s₀.book.used) (n : a₁ ∈ c.available s₀ F) (d : c.proxy s₁ a₁ ≠ none) :
    pieces c s₁ F + 1 ≤ pieces c s₀ F := by
  have t := released v l (mem_filter.mp n).1 d
  have h : insert (s₀.book.key a₁) ((c.available s₁ F).image s₀.book.key) ⊆
      freeKeys c s₀ F := insert_subset (mem_image_of_mem _ n) (image_mono _ (v.available u l))
  have y := card_le_card h
  rw [card_insert_of_notMem t] at y
  exact (Nat.add_le_add_right (move_keys (c:=c) v l) 1).trans y

theorem two_closed (u : Ready A S L c okay s₀) (v : Stage s₀ s₁ n₀)
    (l : F ⊆ s₀.book.used) (m : a₁ ∈ F) (n : a₂ ∈ F)
    (p : Clean c s₀ a₁ a₂) (x : c.proxy s₁ a₁ ≠ none) (y : c.proxy s₁ a₂ ≠ none) :
    pieces c s₁ F + 2 ≤ pieces c s₀ F := by
  let Z := (c.available s₁ F).image s₀.book.key
  have t : s₀.book.key a₂ ∉ Z := released v l n y
  have q : s₀.book.key a₁ ∉ insert (s₀.book.key a₂) Z :=
    fun t => released v l m x ((mem_insert.mp t).resolve_left p.1)
  have h : insert (s₀.book.key a₁) (insert (s₀.book.key a₂) Z) ⊆ freeKeys c s₀ F :=
    insert_subset (mem_image_of_mem _ (mem_filter.mpr ⟨m,p.2.1⟩))
      (insert_subset (mem_image_of_mem _ (mem_filter.mpr ⟨n,p.2.2⟩))
        (image_mono _ (v.available u l)))
  have b := card_le_card h
  rw [card_insert_of_notMem q,card_insert_of_notMem t] at b
  exact (Nat.add_le_add_right (move_keys (c:=c) v l) 2).trans b

end Novel
end Memo
end
end FastLDMI.Blocking.Route.Pipe

