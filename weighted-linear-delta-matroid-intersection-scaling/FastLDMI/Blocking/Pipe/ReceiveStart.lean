import FastLDMI.Blocking.Pipe.Receiver

/-! Determinism, activation and room for a scheduled outer comparison. -/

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

theorem Receiver.after :
    (b.advance T j t₀ p₀).final.tape = p₀.next := by
  unfold advance
  cases p₀.reply <;> rfl

theorem Receive.unique (k : Deck.Unique step)
    (v : Receive A S L c step b j a) (w : Receive A S L c step b j a') : a = a' := by
  cases v with
  | skip e =>
    cases w with
    | skip => rfl
    | call n => exact (n e).elim
  | call n t p =>
    cases w with
    | skip e => exact (n e).elim
    | call _ t' p' =>
      obtain ⟨rfl,_⟩ := t.deterministic _ _ t'
      rw [p.unique k p']

theorem Admissible.prepare (u : Receptive A S L c okay b)
    (p : Admissible c S L F b.tape j)
    (q : Lane.Ask c.row (L \ S) c.H b.forecast A j.x j.y t₀
      (cluster (L \ S) b.forecast t₀.visited)) :
    Supplied A S L c b.forecast (j.start b.tape) (j.supply t₀) := by
  obtain ⟨_,_,x,y⟩ := p.activate u.ready
  exact ⟨x,y,q⟩

def roomFor (c : Machine I X) (T : Finset I) (b : Receiver X I K Y) :=
  4 * (anchors c.H b.forecast T).card + 6

theorem fits (u : Receptive A S L c okay b)
    (q : Lane.Ask c.row (L \ S) c.H b.forecast A j.x j.y t₀
      (cluster (L \ S) b.forecast t₀.visited))
    (n : roomFor c (L \ S) b ≤ b.tape.spare.length) :
    units (j.supply t₀).tree ≤ (j.start b.tape).spare.length := by
  rw [Packet.static.2.2]
  change 4 * t₀.splits + 2 ≤ _
  unfold roomFor at n
  have f := q.charge u.context.scheme
  unfold Lane.Tree.extra at f
  omega

theorem receive (g : Deck.Good A S L c.H okay step)
    (u : Receptive A S L c okay b)
    (v : Admissible c S L F b.tape j)
    (n : roomFor c (L \ S) b ≤ b.tape.spare.length) :
    ∃ a, Receive A S L c step b j a := by
  by_cases y : b.gate j.a = b.gate j.b
  · exact ⟨_,.skip y⟩
  obtain ⟨t,W,d⟩ := Lane.ask c.row u.context.scheme j.x j.y
  rw [d.report] at d
  obtain ⟨p,z⟩ := compare_exists g u.context (v.activate u.ready).1
    (v.prepare u d) (fits u d n)
  exact ⟨_,.call y d z⟩

end Memo
end
end FastLDMI.Blocking.Route.Pipe
