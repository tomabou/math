import FastLDMI.Blocking.Pipe.SpentUnion

/-! Lifting the depth-first search potential to all names of an enclosing comparison. -/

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

theorem Stage.attach : Stage s₀ (s₀.attach a₁ a₂ U) 0 :=
  ⟨Persists.link,Subset.rfl,le_rfl⟩

theorem Stage.after : Stage s₀ (s₀.after a₁ a₂ ans) 0 := by
  cases ans
  · exact .attach
  exact .refl

theorem Stage.blend : Stage s₀ (s₀.blend a₁ a₂ e ans) 0 := by
  cases ans
  · exact .attach
  exact .refl

theorem Deck.free_some : i ∈ (c.deck s₀ e).free b₀ U ↔
    i ∈ U ∧ c.proxy (s₀.transfer b₀ y₀) (c.ord i) = none := mem_filter

theorem bound_group (t : Stage s₀ s₁ n₀) (u : Stage (s₁.transfer b₀ y₀) s₂ n₁)
    (r : Persists s₁.book b₀) (h : F ⊆ s₀.book.used) :
    s₁.book.groups (insert e F) ≤ s₀.book.groups F + 1 ∧
    s₂.book.groups F ≤ b₀.groups (insert e F) := by
  refine ⟨groups_insert.trans (Nat.add_le_add (t.progress.groups_le h) le_rfl),?_⟩
  exact (u.progress.groups_le ((h.trans t.progress.sub).trans r.sub)).trans
    (groups_mono (subset_insert _ _))

theorem visible_stage (u : Ready A S L c okay s₀) (v : Stage s₀ s₁ n₀)
    (l : F ⊆ s₀.book.used) (h : ∀ i ∈ U, c.ord i ∈ F) :
    ∀ i ∈ (c.deck s₁ e).free s₁.book U, c.ord i ∈ c.available s₀ F := by
  intro i t
  obtain ⟨z,y⟩ := mem_filter.mp t
  exact mem_filter.mpr ⟨h i z,v.proxies u (l (h _ z)) y⟩

theorem visible_end (u : Ready A S L c okay (s₁.transfer b₀ y₀))
    (v : Stage (s₁.transfer b₀ y₀) s₂ n₀)
    (l : F ⊆ s₁.book.used) (h : ∀ i ∈ U, c.ord i ∈ F)
    (p : Persists s₁.book b₀) :
    ∀ i ∈ (c.deck s₁ e).free s₁.book U,
      c.ord i ∈ c.available s₂ F → i ∈ (c.deck s₁ e).free b₀ U := by
  intro i t m
  have z := (mem_filter.mp t).1
  exact mem_filter.mpr ⟨z,v.proxies u (p.sub (l (h i z))) (mem_filter.mp m).2⟩

end Memo
end
end FastLDMI.Blocking.Route.Pipe
