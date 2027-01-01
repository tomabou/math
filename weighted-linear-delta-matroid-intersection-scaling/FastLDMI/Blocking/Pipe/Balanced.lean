import FastLDMI.Blocking.Pipe.TableCost

/-! Addition of the two input deposits to the traversal charge. -/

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

theorem charge (u : Receptive A S L c okay b)
    (t : Traced c (L \ S) F courier b)
    (v : Admissible c S L F b.tape j)
    (l : Limit c m (j.start b.tape) (j.names F) p₀ (part t₀ p₀.paid))
    (q : Transit c (L \ S) (j.names F) courier (j.start b.tape) p₀.next
      (p₀.visits + part t₀ p₀.paid))
    (trace : Traced c (L \ S) (j.names F) courier (b.advance (L \ S) j t₀ p₀).final)
    (active : 1 + carry p₀.reply (regions (b.advance (L \ S) j t₀ p₀).final.gate (j.names F))
      + F.card ≤ regions b.gate F + (j.names F).card + bonus p₀.reply 1)
    (cuts : part t₀ p₀.paid +
      carry p₀.reply (held (b.advance (L \ S) j t₀ p₀).final c (L \ S) (j.names F)) ≤
      6 + held b c (L \ S) F + bonus p₀.reply (4 * (j.names F).card))
    (sched : units t₀ + carry p₀.reply
      (roomValue (b.advance (L \ S) j t₀ p₀).final c (L \ S)) ≤
      6 + roomValue b c (L \ S)) :
    Charge c (L \ S) m courier b F (j.names F) (b.advance (L \ S) j t₀ p₀) := by
  have p := v.deposit (m:=m) u.ready t.active
  refine ⟨trace,?_,?_,?_,active,cuts,sched⟩
  · rw [Receiver.after]
    change _ + c.reserve _ _ p₀.reply + _ ≤ _ + bonus p₀.reply 1
    have a := p.credit
    have d := l.demand
    omega
  · rw [Receiver.after]
    change p₀.visits + c.after _ _ p₀.reply + _ ≤ _ + part t₀ p₀.paid +
      bonus p₀.reply (j.names F).card
    have a := p.fuel
    have d := l.visits
    omega
  have r := q.calls
  rw [Packet.static.1] at r
  rw [Receiver.after]
  exact r

end Memo
end
end FastLDMI.Blocking.Route.Pipe
