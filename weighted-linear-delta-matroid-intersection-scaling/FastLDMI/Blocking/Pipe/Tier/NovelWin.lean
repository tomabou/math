import FastLDMI.Blocking.Pipe.Tier.NovelLoss

/-! A winning interruption may release all remaining native credits, with one residual allowance. -/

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

variable {ys zs : List (Arrival X I K Y)}

variable {ms ns : List (Mail X I K)} {idx : Y → ℕ} {win : Bool} {y₂ : Y}
    {letter : Mail X I K}

variable {sink : Sink X Y I K} {s t t' : Journal X Y I K}

variable {p : Ports X} {budget : ℕ} {a₁ a₂ : X}


namespace Novel
variable {O P₀ Z₀ : Finset X} {w₀ w₁ : ℕ}

variable {r : Reader I X}

variable {b₀ b₁ b₂ : Memo X I K}
    {s₀ s₁ s₂ s₃ : Tape X I K (Journal X Y I K)}
    {ok : Journal X Y I K → Prop}
    {p₀ p₁ p₂ : Notice X I K (Journal X Y I K)}
    {b : Receiver X I K (Journal X Y I K)}
    {a a' : Arrival X I K (Journal X Y I K)}
    {ys zs : List (Arrival X I K (Journal X Y I K))}
open Conveyor

theorem win_paid
    (g : Deck.Good A S L c.H ok (logged sink))
    (u : Receptive A S L c ok b)
    (t : Traced c (L \ S) F (journal sink) b)
    (v : Admissible c S L F b.tape j)
    (q : Supplied A S L c b.forecast (j.start b.tape) (j.supply t₀))
    (p : Compare A S L c (logged sink) b.forecast b.truth (j.start b.tape) (j.supply t₀) p₀)
    (f : SuppliedNames c b.forecast (j.start b.tape) (j.supply t₀) (j.names F) p₀.paid)
    (e : p₀.reply = .win plan)
    (n : units t₀ ≤ (j.start b.tape).spare.length)
    (pool : Pool c (L \ S) O F)
    (report : Reportable c (L \ S) (j.names F) p₀.next (journal sink)) :
    ∃ fee ≤ part t₀ p₀.paid,
      Tight (followB true A S L c) true c ⟨b.forecast,.root j,.stop⟩
        (j.start b.tape) t₀ p₀ fee ∧
      Balance r c (L \ S) O F (j.names F) b
        (b.advance (L \ S) j t₀ p₀) (first F j) fee := by
  obtain ⟨y,z,_⟩ := v.activate u.ready
  have G := (Report.toVerified (p.valid g u.context y q n)).growth
  have I : Limit c Journal.meter (j.start b.tape) (j.names O) p₀ (part t₀ p₀.paid) :=
    p.part_limit g journal_meter t.access.order.injective u.context y q n
      ((pool.extend v).slim y u.context.scheme f)
  have H := project_bound u.context q p .stop
  refine ⟨_,le_rfl,H,?_⟩
  have D := I.demand
  rw [e,Machine.reserve,bonus,Machine.credit,start_demand] at D
  have x := loose_two (s₀:=j.start b.tape) (c:=c) (a₁:=j.a) (a₂:=j.b) (F:=O)
  have d := two_loose c (j.start b.tape) j.a j.b
  have y := card_le_card (z.available u.ready (pool.has.trans t.active))
  have X := tight_increment (r:=r) report G H
  rw [start_expense,start_demand] at X
  have l : part t₀ p₀.paid ≤ 6 + 4*(localNames c (L \ S) (j.names F) b.forecast).card :=
    part_local u.context.scheme q.route f.toRich
  rw [v.local u] at l
  have w := card_le_card (Packet.enlarges (j:=j) (F:=F))
  unfold Balance total stock mass
  rw [Receiver.after]
  change _ + _ + carry p₀.reply _ + _ ≤ _ + bonus p₀.reply _
  rw [e,carry,bonus]
  unfold Packet.names at D
  omega

end Novel
end Memo
end
end FastLDMI.Blocking.Route.Pipe

