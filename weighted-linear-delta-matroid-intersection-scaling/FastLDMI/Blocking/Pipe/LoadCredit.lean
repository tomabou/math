import FastLDMI.Blocking.Pipe.ForwardCost

/-! The fresh prefix residual has exactly one sponsoring endpoint. The zero-slope case shares its proxy immediately. -/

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

theorem Bypass.limit (g : Deck.Good A S L c.H okay step)
    (meter : Deck.Meters step okay m) (h : Function.Injective c.ord)
    (u : Ready A S L c okay s₀) (t : Bypass c L step s₀ a₁ a₂ s₁ ans R tr)
    (l : a₁ ∈ F) (r : a₂ ∈ F) (rich : Rich c φ s₀ F R) :
    Limit c m s₀ F (Notice.out s₁ a₃ ans R tr) 1 := by
  cases t with
  | same => exact .idle
  | right _ w => exact w.limit g meter h u l r rich
  | left _ _ w => exact w.limit g meter h u r l rich

omit [Fintype I]

theorem Machine.loaded :
    (c.load s₀ a₁ a₂ e μ).listed = insert e s₀.listed ∧
    (c.load s₀ a₁ a₂ e μ).child = s₀.child := by
  unfold load
  split <;> exact ⟨rfl,rfl⟩

theorem Machine.both (v : slope c.row c.H (s₀.book.val a₁) (s₀.book.val a₂) = 0) :
    c.proxy (c.load s₀ a₁ a₂ e μ) a₂ ≠ none := by
  intro t
  rw [load,if_pos v,unclaimed] at t
  exact t e (mem_insert_self _ _) joined_key

theorem Ready.later (u : Ready A S L c okay s₀)
    (f : Flat c.H (s₀.book.val a₁) (s₀.book.val a₂))
    (v : First c.row c.H (s₀.book.val a₁) (s₀.book.val a₂))
    (q : slope c.row c.H (s₀.book.val a₁) (s₀.book.val a₂) ≠ 0)
    (n : i ∈ L \ S) (b : c.ord i = a₂) :
    Prior c.H (s₀.book.val a₁) i := by
  intro j w z
  have t := slope_ok f v j w
  simp only [reduce,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_eq_zero] at t
  exact u.earlier n b _ w (t.symm ▸ mul_ne_zero q z)

end Memo
end
end FastLDMI.Blocking.Route.Pipe
