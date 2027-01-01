import FastLDMI.Blocking.Pipe.Transit

/-! A relay may forward an old public proxy. It can never choose an unrepresented ordinary column. -/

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

theorem Reportable.replace (s : Reportable c (L \ S) F s₀ courier)
    (u : Ready A S L c okay s₀) (h : Access c (L \ S) F)
    (l : a₁ ∈ s₀.book.used) (p : Eligible c.ord c.base (L \ S) F a₁) :
    Eligible c.ord c.base (L \ S) F (c.replace s₀ a₁) ∧
    Adverts c.ord (L \ S) F s₀.listed s₀.book (c.proxy s₀ a₁)
      (s₀.book.val (c.replace s₀ a₁)) := by
  have z := u.replace l
  refine ⟨s.catalog _ l p _ z.1 z.2.1,?_⟩
  intro a f
  have n := u.listed l (by rw [f];simp)
  exact (s.orderly u h).send (u.deck n) s.catalog l p a f

theorem Relay.transit (g : Deck.Good A S L c.H okay step)
    (u : Ready A S L c okay s₀) (h : Access c (L \ S) F)
    (t : Relay c L step s₀ a₁ a₂ s₁ ans R tr)
    (s : Reportable c (L \ S) F s₀ courier)
    (l : a₁ ∈ s₀.book.used) (n : a₂ ∈ s₀.book.used)
    (a : Eligible c.ord c.base (L \ S) F a₁)
    (b : Eligible c.ord c.base (L \ S) F a₂)
    (r : ∀ i ∈ R, i ∈ c.H → c.ord (c.base i) ∈ F) :
    Transit c (L \ S) F courier s₀ s₁ (tr.splits + 1) := by
  cases t with
  | run m z =>
    obtain ⟨f,x⟩ := s.replace u h l a
    obtain ⟨w,y⟩ := s.replace u h n b
    refine z.transit g u h s (u.listed n m) (u.replace l).1 f w ?_ x r
    apply (y (c.replace s₀ a₂) ?_).2.2
    change c.proxy s₀ a₂ = some ((c.proxy s₀ a₂).getD a₂)
    cases e : c.proxy s₀ a₂ with
    | none => exact (m e).elim
    | some => rfl

theorem Bypass.transit (g : Deck.Good A S L c.H okay step)
    (u : Ready A S L c okay s₀) (h : Access c (L \ S) F)
    (t : Bypass c L step s₀ a₁ a₂ s₁ ans R tr)
    (s : Reportable c (L \ S) F s₀ courier)
    (l : a₁ ∈ s₀.book.used) (n : a₂ ∈ s₀.book.used)
    (a : Eligible c.ord c.base (L \ S) F a₁)
    (b : Eligible c.ord c.base (L \ S) F a₂)
    (r : ∀ i ∈ R, i ∈ c.H → c.ord (c.base i) ∈ F) :
    Transit c (L \ S) F courier s₀ s₁ (tr.splits + 1) := by
  cases t with
  | same => exact ⟨s,Nat.le_add_right ..⟩
  | right _ w => exact w.transit g u h s l n a b r
  | left _ _ w => exact w.transit g u h s n l b a r

end Memo
end
end FastLDMI.Blocking.Route.Pipe
