import FastLDMI.Blocking.Pipe.Replay

/-! A provisional request can expose at most one distinct root outside its own slab, including an interrupted successful request. -/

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
omit [Fintype I]

theorem ask_early (g : Scheme T H φ A)
    (p : Lane.Ask o T H φ A x y t₀ U) :
    (t₀.visited.image φ \ H).card ≤ 1 := by
  cases p with
  | done => simp [Lane.Tree.visited]
  | @fork k t₁ t₂ V W z a b =>
    have m := (test_some z).last.1
    have c := Lane.Valid.start (x:=x) (y:=y) g m
    have d := a.follow g m
    rw [Lane.Tree.visited,image_insert,image_union]
    by_cases n : t₂.visited.Nonempty
    · have v := b.inside g d n
      rw [Lane.follow_seats] at v
      have u : insert (φ k) (t₁.visited.image φ) ⊆ H :=
        insert_subset (v ((a.full c).fixed g (a.origin g m))) (by
          intro i t
          obtain ⟨j,r,rfl⟩ := mem_image.mp t
          exact v ((a.full c).fixed g (a.visit_subset g c r)))
      rw [←insert_union,union_sdiff_distrib,sdiff_eq_empty_iff_subset.mpr u,empty_union]
      exact b.left_at_most_one g d
    rw [not_nonempty_iff_eq_empty.mp n,image_empty,union_empty]
    by_cases l : t₁.visited.Nonempty
    · have h : φ k ∈ H := a.inside g c l (by
        rw [Lane.start_seats]
        exact (g.root (g.later m)).1)
      have e : insert (φ k) (t₁.visited.image φ) \ H = t₁.visited.image φ \ H := by
        ext i
        simp only [mem_sdiff,mem_insert]
        grind
      rw [e]
      exact a.left_at_most_one g c
    rw [not_nonempty_iff_eq_empty.mp l,image_empty]
    exact (card_le_card sdiff_subset).trans (by simp)

end Memo
end
end FastLDMI.Blocking.Route.Pipe
