import FastLDMI.Blocking.Pipe.ChainCharge

/-! Exact input and output stream consumed before a return or the first win. -/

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

variable {j : Packet I X K} {z₀ z₁ z₂ : X → X}

variable {b : Receiver X I K Y} {a a' : Arrival X I K Y}

variable {qs rs : List (Packet I X K)} {b₁ b₂ : Receiver X I K Y}
    {a₀ a₁ a₂ : Arrival X I K Y}

inductive Stream (A : I → I → K) (S L : Finset I) (c : Machine I X)
    (step : Deck.Child X Y I K) :
    Receiver X I K Y → List (Packet I X K) → List (Arrival X I K Y) →
      Arrival X I K Y → Prop
  | nil {b} : Stream A S L c step b [] [] b.idle
  | win {b j a plan} :
      Receive A S L c step b j a → a.reply = .win plan →
      Stream A S L c step b [j] [a] a
  | more {b j a W qs ys q} :
      Receive A S L c step b j a → a.reply = .loss W →
      Stream A S L c step a.final qs ys q →
      Stream A S L c step b (j :: qs) (a :: ys) (a.cont q)

variable {ys zs : List (Arrival X I K Y)}

theorem Stream.length (p : Stream A S L c step b qs ys a) :
    ys.length = qs.length := by
  induction p <;> simp_all

theorem Stream.trail (p : Stream A S L c step b qs ys a) :
    Trail step b.tape.child a.final.tape.child a.paid (wins a.reply) := by
  induction p with
  | nil => exact .stay
  | win t => exact t.trail
  | more v e w ih =>
    have q := v.trail
    rw [e] at q
    exact .more q ih

theorem Stream.unique (k : Deck.Unique step)
    (p : Stream A S L c step b qs ys a)
    (q : Stream A S L c step b qs zs a') :
    ys = zs ∧ a = a' := by
  induction p generalizing a' zs with
  | nil => cases q;exact ⟨rfl,rfl⟩
  | win x r =>
    cases q with
    | win y =>
      obtain rfl := x.unique k y
      exact ⟨rfl,rfl⟩
    | more y h =>
      obtain rfl := x.unique k y
      rw [h] at r
      contradiction
  | more x h p ih =>
    cases q with
    | win y r =>
      obtain rfl := x.unique k y
      rw [h] at r
      contradiction
    | more y _ q =>
      obtain rfl := x.unique k y
      obtain ⟨rfl,rfl⟩ := ih q
      exact ⟨rfl,rfl⟩

end Memo
end
end FastLDMI.Blocking.Route.Pipe
