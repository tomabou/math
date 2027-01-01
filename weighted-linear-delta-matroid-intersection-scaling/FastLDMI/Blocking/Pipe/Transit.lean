import FastLDMI.Blocking.Pipe.TrackLog

/-! Submission to the depth-first walk contributes at most one call beyond its explicit visits. -/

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

structure Transit (c : Machine I X) (T : Finset I) (F : Finset X)
    (courier : Courier step) (s t : Tape X I K Y) (n : ℕ) : Prop where
  final : Reportable c T F t courier
  calls : courier.calls t.child ≤ courier.calls s.child + n

theorem Submit.transit (g : Deck.Good A S L c.H okay step)
    (u : Ready A S L c okay s₀) (h : Access c (L \ S) F)
    (t : Submit c L step s₀ tag a₁ e s₁ ans R tr)
    (s : Reportable c (L \ S) F s₀ courier)
    (n : e ∈ s₀.listed) (l : a₁ ∈ s₀.book.used)
    (a : Eligible c.ord c.base (L \ S) F a₁)
    (b : Eligible c.ord c.base (L \ S) F e) (d : Exportable c.ord (L \ S) F e)
    (v : Adverts c.ord (L \ S) F s₀.listed s₀.book tag (s₀.book.val a₁))
    (r : ∀ i ∈ R, i ∈ c.H → c.ord (c.base i) ∈ F) :
    Transit c (L \ S) F courier s₀ s₁ (tr.splits + 1) := by
  cases t with
  | @run m y _ _ _ w =>
    have q := w.deliveries g (s.orderly u h) (u.deck n) u.good s.toLedger b d v r
    have z : Reportable c (L \ S) F (s₀.transfer m y) courier := ⟨q,s.ords⟩
    have f := w.persists
    refine ⟨?_,?_⟩
    · cases ans
      · exact z.attach (u.known.mono f) (f.sub l) (f.sub (u.known _ n).1) a b
      exact z
    rw [←add_assoc]
    cases ans <;> exact w.calls courier

omit [Fintype I] in
theorem Transit.weaken (a : Transit c T F courier s₀ s₁ n₀) (z : n₀ ≤ n₁) :
    Transit c T F courier s₀ s₁ n₁ :=
  ⟨a.final,a.calls.trans (Nat.add_le_add le_rfl z)⟩

end Memo
end
end FastLDMI.Blocking.Route.Pipe
