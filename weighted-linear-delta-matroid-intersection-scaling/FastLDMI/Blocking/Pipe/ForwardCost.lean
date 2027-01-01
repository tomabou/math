import FastLDMI.Blocking.Pipe.CostChain

/-! A prefix relay spends at most the ticket of its unrepresented input. -/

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

omit [Fintype I] in
theorem Submit.unchanged (t : Submit c L step s₀ tag a₁ e s₁ ans R tr) :
    s₁.listed = s₀.listed := by
  cases t
  cases ans <;> rfl

omit [Fintype I] in
theorem Submit.links (t : Submit c L step s₀ tag a₁ e s₁ ans R tr)
    (z : ans = none) : s₁.book.key a₁ = s₁.book.key e := by
  subst ans
  cases t
  exact joined_key

omit [Fintype I] in
theorem unavailable (l : e ∈ s₀.listed) (v : s₀.book.key a₁ = s₀.book.key e) :
    a₁ ∉ c.available s₀ F := fun z => (free_iff.mp z).2 e l v.symm

theorem Relay.limit (g : Deck.Good A S L c.H okay step)
    (meter : Deck.Meters step okay m) (h : Function.Injective c.ord)
    (u : Ready A S L c okay s₀) (t : Relay c L step s₀ a₁ a₂ s₁ ans R tr)
    (l : a₁ ∈ F) (r : a₂ ∈ F) (rich : Rich c φ s₀ F R) :
    Limit c m s₀ F (Notice.out s₁ a₃ ans R tr) 1 := by
  cases t with
  | @run p _ tr n w =>
    have z := u.listed (rich.active r) n
    suffices j : Limit c m s₀ F (Notice.out s₁ a₃ p R tr) 1 by
      exact j.out (by cases p <;> rfl)
    cases k : c.proxy s₀ a₁ with
    | some i =>
      refine w.limit (E:=∅) g meter h u u .refl z .refl rich
        (disjoint_empty_right _) (empty_subset _) (fun _ => disjoint_empty_left _) rfl rfl ?_
      rw [w.unchanged,k]
      exact le_rfl
    | none =>
      have v : c.replace s₀ a₁ = a₁ := by
        change (c.proxy s₀ a₁).getD _ = _
        rw [k]
        rfl
      rw [v] at w
      refine w.limit (E:={a₁}) g meter h u u .refl z .refl rich
        (disjoint_singleton_right.mpr (w.no_prior g u z (fun _ b e => u.earlier b e)))
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨l,k⟩)) ?_ rfl rfl ?_
      · intro b
        exact disjoint_singleton_left.mpr
          (unavailable (w.unchanged.symm ▸ z) (w.links b))
      rw [w.unchanged,k,card_singleton]
      exact le_rfl

end Memo
end
end FastLDMI.Blocking.Route.Pipe
