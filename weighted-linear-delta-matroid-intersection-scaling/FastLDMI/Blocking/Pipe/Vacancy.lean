import FastLDMI.Blocking.Pipe.Account

/-! Once any member of a group has been used as a prefix proxy, no member is again eligible for a new name. -/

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

theorem Machine.unclaimed :
    c.proxy s₀ a₁ = none ↔ ∀ a ∈ s₀.listed, s₀.book.key a ≠ s₀.book.key a₁ := by
  refine ⟨fun h => find_empty h,fun h => ?_⟩
  have r := c.slot.peak_max (s₀.listed.filter fun a => s₀.book.key a = s₀.book.key a₁)
  unfold Machine.proxy find
  cases z : c.slot.peak _ with
  | none => rfl
  | some a =>
    rw [z] at r
    obtain ⟨m,n⟩ := mem_filter.mp r.1
    exact (h _ m n).elim

theorem free_iff :
    a₁ ∈ c.available s₀ F ↔ a₁ ∈ F ∧
      ∀ a ∈ s₀.listed, s₀.book.key a ≠ s₀.book.key a₁ := by
  rw [Machine.available,mem_filter,Machine.unclaimed]

theorem Stage.proxies (u : Ready A S L c okay s₀) (p : Stage s₀ s₁ n₀)
    (v : a₁ ∈ s₀.book.used) (k : c.proxy s₁ a₁ = none) :
    c.proxy s₀ a₁ = none := by
  rw [Machine.unclaimed] at k ⊢
  intro a m e
  exact k _ (p.listed m) (p.progress.group _ (u.known _ m).1 _ v e)

theorem Stage.available (u : Ready A S L c okay s₀) (p : Stage s₀ s₁ n₀)
    (l : F ⊆ s₀.book.used) : c.available s₁ F ⊆ c.available s₀ F := by
  intro a m
  obtain ⟨v,e⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨v,p.proxies u (l v) e⟩

theorem Stage.fuel (u : Ready A S L c okay s₀) (p : Stage s₀ s₁ n₀)
    (l : F ⊆ s₀.book.used) : c.fuel s₁ F ≤ c.fuel s₀ F :=
  Nat.add_le_add (card_le_card (p.available u l)) (p.progress.groups_le l)

theorem free_cap : (c.available s₀ F).card ≤ F.card := card_le_card (filter_subset _ _)

theorem fuel_cap : c.fuel s₀ F ≤ 2 * F.card := by
  rw [two_mul]
  exact Nat.add_le_add free_cap groups_le

end Memo
end
end FastLDMI.Blocking.Route.Pipe
