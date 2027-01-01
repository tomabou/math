import FastLDMI.Blocking.Pipe.ActiveJob

/-! Closing a comparison only links endpoints. It generates no lower requests. -/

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
omit [Fintype I]

theorem Reportable.start (s : Reportable c (L \ S) F s₀ courier)
    (u : Ready A S L c okay s₀) (n : 0 < s₀.spare.length) :
    Reportable c (L \ S) F (j₀.load A s₀ k) courier ∧
    (j₀.load A s₀ k).child = s₀.child := by
  unfold Job.load
  split
  · exact ⟨s,rfl⟩
  exact ⟨s.write u (u.head n) false,rfl⟩

theorem Transit.confirm (s : Transit c T F courier s₀ p₀.next n₀)
    (u : Ready A S L c okay p₀.next) (x : a₁ ∈ p₀.next.book.used)
    (y : a₂ ∈ p₀.next.book.used)
    (a : Eligible c.ord c.base T F a₁) (b : Eligible c.ord c.base T F a₂) :
    Transit c T F courier s₀ (p₀.confirm a₁ a₂ q₀).next n₀ := by
  cases q₀
  · exact ⟨s.final.attach u.known x y a b,s.calls⟩
  exact s

theorem Transit.seal (s : Transit c T F courier s₀ p₀.next n₀)
    (u : Ready A S L c okay p₀.next) (x : a₁ ∈ p₀.next.book.used)
    (y : a₂ ∈ p₀.next.book.used)
    (a : Eligible c.ord c.base T F a₁) (b : Eligible c.ord c.base T F a₂)
    (l : n₀ ≤ p₀.visits + n₁) :
    let p := (p₀.seal (L \ S) ψ a₁ a₂ U V).retire W
    Transit c T F courier s₀ p.next (p.visits + n₁) := by
  have t := s.confirm (p₀:=p₀) (q₀:=cover (L \ S) ψ U V p₀.reply) u x y a b
  let p := p₀.seal (L \ S) ψ a₁ a₂ U V
  change Transit c T F courier s₀ (p.retire W).next ((p.retire W).visits + n₁)
  unfold Notice.retire
  split <;> exact t.weaken l

theorem Transit.move (s : Transit c T F courier s₀ s₁ n₀)
    (v : s₀.child = s₂.child) :
    Transit c T F courier s₂ s₁ n₀ :=
  ⟨s.final,by rw [←v];exact s.calls⟩

theorem Transit.chain (s : Transit c T F courier s₀ s₁ n₀)
    (r : Transit c T F courier s₁ s₂ n₁) :
    Transit c T F courier s₀ s₂ (n₀ + n₁) := by
  refine ⟨r.final,?_⟩
  rw [←add_assoc]
  exact r.calls.trans (Nat.add_le_add s.calls le_rfl)

end Memo
end
end FastLDMI.Blocking.Route.Pipe
