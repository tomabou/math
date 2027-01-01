import FastLDMI.Blocking.Pipe.Funds

/-! Combining the exact search traversal with accounting for its wrappers. -/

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

theorem Submit.limit (g : Deck.Good A S L c.H okay step)
    (meter : Deck.Meters step okay m) (h : Function.Injective c.ord)
    (u : Ready A S L c okay s₀) (v : Ready A S L c okay s₁)
    (p : Stage s₀ s₁ n₀) (known : e ∈ s₁.listed)
    (t : Submit c L step s₁ tag a₁ e s₂ ans R tr)
    (z : Stage s₂ s₃ n₁)
    (rich : Rich c φ s₀ F R)
    (separate : Disjoint (c.fresh s₁ tr) E)
    (source : E ⊆ c.available s₀ F)
    (target : ans = none → Disjoint E (c.available s₃ F))
    (initial : s₁.child = s₀.child) (last : s₃.child = s₂.child)
    (acts : s₃.listed.card + Deck.anon tag ≤ s₀.listed.card + E.card) :
    Limit c m s₀ F (Notice.out s₃ a₂ ans R tr) 1 := by
  cases t with
  | run w =>
    apply w.limit g meter h u v p known (Stage.after.chain z) rich separate source target
      initial _ acts
    rw [last]
    cases ans <;> rfl

theorem Submit.no_prior (g : Deck.Good A S L c.H okay step)
    (v : Ready A S L c okay s₁) (known : e ∈ s₁.listed)
    (t : Submit c L step s₁ tag a₁ e s₂ ans R tr)
    (earlier : ∀ i ∈ L \ S, c.ord i = a₂ → Prior c.H (s₁.book.val a₁) i) :
    a₂ ∉ c.fresh s₁ tr := by
  cases t with
  | run w =>
    intro z
    obtain ⟨i,r,rfl⟩ := mem_image.mp z
    obtain ⟨j,n,rfl⟩ := mem_image.mp (mem_filter.mp r).1
    obtain ⟨u,k⟩ := w.scope g (v.deck known) v.good
    have m := v.diag.roots _ (v.diag.later (u n))
    exact (not_lt.mpr m.2.2) (k _ (earlier _ m.1 rfl) _ n)

omit [Fintype I] in
theorem Machine.represented (h : c.proxy s₀ a₁ ≠ none) :
    a₁ ∉ c.fresh s₀ tr := by
  intro z
  obtain ⟨i,r,rfl⟩ := mem_image.mp z
  exact h (mem_filter.mp r).2

omit [Fintype I] in
theorem Ready.earlier (u : Ready A S L c okay s₀)
    (n : i ∈ L \ S) (q : c.ord i = a₁) :
    Prior c.H (s₀.book.val a₁) i := by
  rw [←q,(u.tracks.ordinary _ n).2]
  exact fun _ _ t => lt_of_not_ge (fun z => t (u.guide.upper _ _ z))

end Memo
end
end FastLDMI.Blocking.Route.Pipe
