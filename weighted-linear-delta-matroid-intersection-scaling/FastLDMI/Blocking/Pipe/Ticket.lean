import FastLDMI.Blocking.Pipe.Retained

/-! The retained part of the scheduled forest is charged to local roots, with one final interruption allowance. -/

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

theorem Compare.post (u : Receptive A S L c okay b)
    (t : Traced c (L \ S) F courier b)
    (v : Admissible c S L F b.tape j)
    (q : Supplied A S L c b.forecast (j.start b.tape) (j.supply t₀))
    (p : Compare A S L c step b.forecast b.truth (j.start b.tape) (j.supply t₀) p₀)
    (f : SuppliedNames c b.forecast (j.start b.tape) (j.supply t₀) (j.names F) p₀.paid)
    (w : Stage (j.start b.tape) p₀.next n₀)
    (l : Reportable c (L \ S) (j.names F) p₀.next courier) :
    Traced c (L \ S) (j.names F) courier (b.advance (L \ S) j t₀ p₀).final := by
  have y := v.open u t
  refine ⟨y.access,?_,?_,?_⟩
  · cases e : p₀.reply with
    | win =>
      rw [Receiver.forecast_win e]
      exact t.exposed.mono Packet.enlarges
    | loss =>
      rw [(Receiver.forecast_of e).1]
      exact (p.local_charge u.context q (t.exposed.mono Packet.enlarges) f.toRich e).1
  · rw [Receiver.after]
    exact f.active.trans w.progress.sub
  rw [Receiver.after]
  exact l

theorem Compare.retained (u : Receptive A S L c okay b)
    (t : Traced c (L \ S) F courier b)
    (v : Admissible c S L F b.tape j)
    (q : Supplied A S L c b.forecast (j.start b.tape) (j.supply t₀))
    (p : Compare A S L c step b.forecast b.truth (j.start b.tape) (j.supply t₀) p₀)
    (f : SuppliedNames c b.forecast (j.start b.tape) (j.supply t₀) (j.names F) p₀.paid) :
    part t₀ p₀.paid + carry p₀.reply
      (held (b.advance (L \ S) j t₀ p₀).final c (L \ S) (j.names F)) ≤
      6 + held b c (L \ S) F + bonus p₀.reply (4 * (j.names F).card) := by
  have d : (t₀.visited.image b.forecast).card = t₀.splits := q.route.distinct u.context.scheme
  cases e : p₀.reply with
  | win =>
    have k := part_cap d t.access.order.injective f.toRich (q.route.here u.context.scheme)
    rw [carry,bonus]
    omega
  | loss =>
    have h : t₀.splits + (localNames c (L \ S) (j.names F)
        (over (L \ S) b.forecast t₀.visited)).card ≤
        (localNames c (L \ S) (j.names F) b.forecast).card + 1 :=
      (p.local_charge u.context q (t.exposed.mono Packet.enlarges) f.toRich e).2
    rw [v.local u] at h
    rw [held,held,(Receiver.forecast_of e).1,carry,bonus,part_eq (t₀:=t₀) (p.retired e) d,units]
    omega

end Memo
end
end FastLDMI.Blocking.Route.Pipe
