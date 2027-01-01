import FastLDMI.Blocking.Pipe.LoadCredit

/-! After a failed rank-one traversal both original names are represented by the same prefix residual. -/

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

theorem Submit.both (t : Submit c L step s₀ tag a₁ e s₁ ans R tr)
    (n : e ∈ s₀.listed) (h : ans = none) :
    Disjoint {a₁,a₂} (c.available (s₁.blend a₁ a₂ e ans) F) := by
  subst ans
  have z : s₁.book.key a₁ = s₁.book.key e := t.links rfl
  have j : e ∈ s₁.listed := t.unchanged.symm ▸ n
  let p := s₁.blend a₁ a₂ e none
  have q : p.book.key a₁ = p.book.key e := by
    have u : s₁.book.key e = s₁.book.key a₁ := z.symm
    change (s₁.book.link a₁ a₂ _).key a₁ = (s₁.book.link a₁ a₂ _).key e
    rw [hit.mpr (.inl rfl),hit.mpr (.inl u)]
  have y : p.book.key a₁ = p.book.key a₂ := joined_key
  exact disjoint_insert_left.mpr ⟨unavailable (s₀:=p) j q,
    disjoint_singleton_left.mpr (unavailable (s₀:=p) j (y.symm.trans q))⟩

theorem Clean.available (p : Clean c s₀ a₁ a₂) (l : a₁ ∈ F) (r : a₂ ∈ F) :
    {a₁,a₂} ⊆ c.available s₀ F :=
  insert_subset_iff.mpr ⟨mem_filter.mpr ⟨l,p.2.1⟩,
    singleton_subset_iff.mpr (mem_filter.mpr ⟨r,p.2.2⟩)⟩

theorem Clean.distinct (p : Clean c s₀ a₁ a₂) : a₁ ≠ a₂ := by
  rintro rfl
  exact p.1 rfl

theorem Clean.swap (p : Clean c s₀ a₁ a₂) : Clean c s₀ a₂ a₁ :=
  ⟨p.1.symm,p.2.2,p.2.1⟩

end Memo
end
end FastLDMI.Blocking.Route.Pipe
