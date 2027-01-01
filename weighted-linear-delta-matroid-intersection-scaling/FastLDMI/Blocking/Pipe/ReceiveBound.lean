import FastLDMI.Blocking.Pipe.Ticket

/-! Entrywise recurrence for the complete forwarding process, before any summation over a stream. -/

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

theorem Receive.charge (g : Deck.Good A S L c.H okay step)
    (meter : Deck.Meters step okay m)
    (u : Receptive A S L c okay b)
    (t : Traced c (L \ S) F courier b)
    (v : Admissible c S L F b.tape j)
    (n : roomFor c (L \ S) b ≤ b.tape.spare.length)
    (a₀ : Receive A S L c step b j a)
    (r : Required c F a.paid) :
    Charge c (L \ S) m courier b F (j.names F) a := by
  cases a₀ with
  | skip => exact skip_charge u t v
  | @call tr p h q y =>
    have z := v.prepare u q
    have l := v.supply (t₀:=tr) (R:=p.paid) u t r
    have d := (v.activate u.ready).1
    have w := fits u q n
    have e := y.part_limit g meter t.access.order.injective u.context d z w l
    have f := v.open u t
    have i := y.transit g f.access u.context d z w f.legal l
    have b := Report.toVerified (y.valid g u.context d z w)
    have j := y.post u t v z l b.growth i.final
    exact Memo.charge u t v e i j (active_charge h) (y.retained u t v z l)
      (full_charge u.context.scheme q)

structure Space (c : Machine I X) (T : Finset I) (N : ℕ)
    (b : Receiver X I K Y) (F : Finset X) : Prop where
  size : F.card ≤ N
  reserve : roomFor c T b + 6 * (N - F.card + regions b.gate F) ≤ b.tape.spare.length

theorem Space.room (h : Space c T n₀ b F) :
    roomFor c T b ≤ b.tape.spare.length := (Nat.le_add_right ..).trans h.reserve

theorem Space.next (h : Space c (L \ S) n₀ b F) (p : Accepted A S L c okay b j a)
    (l : Charge c (L \ S) m courier b F G a) (e : a.reply = .loss W)
    (z : G.card ≤ n₀) : Space c (L \ S) n₀ a.final G := by
  have u := l.active
  have v := l.schedule
  rw [e,carry,bonus] at u
  rw [e,carry] at v
  have d := p.progress.space
  have t := h.reserve
  refine ⟨z,?_⟩
  unfold roomFor at t ⊢
  unfold roomValue at v
  omega

end Memo
end
end FastLDMI.Blocking.Route.Pipe
