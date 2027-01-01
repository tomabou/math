import FastLDMI.Blocking.Pipe.BothCredit

/-! New child names in a clean rank-one comparison need no extra allowance on a loss. -/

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

theorem Prepare.limit (g : Deck.Good A S L c.H okay step)
    (meter : Deck.Meters step okay m) (h : Function.Injective c.ord)
    (u : Ready A S L c okay s₀) (t : Prepare c L step s₀ a₁ a₂ s₁ ans R tr)
    (l : a₁ ∈ F) (r : a₂ ∈ F) (rich : Rich c φ s₀ F R) (p : Clean c s₀ a₁ a₂)
    (f : Flat c.H (s₀.book.val a₁) (s₀.book.val a₂))
    (q : First c.row c.H (s₀.book.val a₁) (s₀.book.val a₂)) :
    Limit c m s₀ F (Notice.out s₁ a₃ ans R tr) 1 := by
  have na : Names s₀.book a₁ (s₀.book.val a₁) := ⟨rich.active l,rfl⟩
  have nb : Names s₀.book a₂ (s₀.book.val a₂) := ⟨rich.active r,rfl⟩
  cases t with
  | stop =>
    have w : Limit c m s₀ F (Notice.out s₀ a₃ none ∅ .leaf) 1 := .idle
    exact w.post u .attach rich.active rfl rfl rfl
  | @lift e μ b _ _ _ v n w =>
    obtain ⟨d,z,x,_⟩ := u.load na nb f q v n
    have k := Machine.loaded (c:=c) (s₀:=s₀) (a₁:=a₁) (a₂:=a₂) (e:=e) (μ:=μ)
    have bound := (z.names na).2
    refine w.limit g meter h u d z x .blend rich ?_ (p.available l r) (w.both x)
      k.2 (by cases ans <;> rfl) ?_
    · apply disjoint_insert_right.mpr
      refine ⟨w.no_prior g d x (fun _ b i => d.earlier b i),disjoint_singleton_right.mpr ?_⟩
      by_cases a : slope c.row c.H (s₀.book.val a₁) (s₀.book.val a₂) = 0
      · exact Machine.represented (Machine.both a)
      exact w.no_prior g d x (fun i b k => by rw [bound];exact u.later f q a b k)
    have j : (b.blend a₁ a₂ e ans).listed = b.listed := by cases ans <;> rfl
    rw [j,w.unchanged,k.1,card_pair p.distinct]
    change (insert e s₀.listed).card + 1 ≤ _
    have z := card_insert_le e s₀.listed
    omega

end Memo
end
end FastLDMI.Blocking.Route.Pipe
