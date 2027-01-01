import FastLDMI.Blocking.Pipe.Tier.NovelBalance

/-! Every failed comparison pays its output width and the expensive part of the replay. -/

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

theorem two_loose (c : Machine I X) (s : Tape X I K Y) (a b : X) :
    loose c s a + loose c s b ≤ 2 := by
  unfold loose
  split <;> split <;> decide

@[simp]
theorem start_demand : (j.start s₀).demand Journal.meter = s₀.demand Journal.meter := by
  rw [Tape.demand,Packet.static.1,Packet.static.2.1];rfl

theorem loss_paid
    (g : Deck.Good A S L c.H ok (logged sink))
    (u : Receptive A S L c ok b)
    (t : Traced c (L \ S) F (journal sink) b)
    (v : Admissible c S L F b.tape j)
    (q : Supplied A S L c b.forecast (j.start b.tape) (j.supply t₀))
    (p : Compare A S L c (logged sink) b.forecast b.truth (j.start b.tape) (j.supply t₀) p₀)
    (f : SuppliedNames c b.forecast (j.start b.tape) (j.supply t₀) (j.names F) p₀.paid)
    (e : p₀.reply = .loss W)
    (n : units t₀ ≤ (j.start b.tape).spare.length)
    (pool : Pool c (L \ S) O F)
    (w : r.L = L \ c.H)
    (report : Reportable c (L \ S) (j.names F) p₀.next (journal sink)) :
    ∃ fee ≤ part t₀ p₀.paid,
      Tight (followB true A S L c) true c ⟨b.forecast,.root j,.stop⟩
        (j.start b.tape) t₀ p₀ fee ∧
      Balance r c (L \ S) O F (j.names F) b
        (b.advance (L \ S) j t₀ p₀) (first F j) fee := by
  obtain ⟨y,z,_⟩ := v.activate u.ready
  have L₀ := pool.has.trans t.active
  have a := v.open u t
  have P := pool.extend v
  have J := p.valid g u.context y q n
  have G := (Report.toVerified J).growth
  have I : Limit c Journal.meter (j.start b.tape) (j.names O) p₀ (part t₀ p₀.paid) :=
    p.part_limit g journal_meter t.access.order.injective u.context y q n (P.slim y u.context.scheme f)
  obtain ⟨fee,k,h,l⟩ := token_budget g a.access u.context y q n P f p e w .stop
  refine ⟨_,k,h,?_⟩
  have C := profit_loss u.ready v t.active pool.has p G I e (J.paired _ e)
  have D := loose_demand (a₁:=j.a) (a₂:=j.b) (O:=O) I e
  rw [start_demand] at D
  have B := two_loose c (j.start b.tape) j.a j.b
  have m := card_le_card (z.available u.ready L₀)
  have V := (z.chain G).available u.ready L₀
  have X := tight_increment (r:=r) report G h
  rw [start_expense,start_demand] at X
  have M := mass_step u t v q p f e
  have cap : fee ≤ 4*t₀.splits + 2 := k.trans part_le
  have bound := other_work (p:=token c (j.start b.tape) j.a j.b)
    (a₁:=(c.available p₀.next O).card) (d₁:=p₀.next.demand Journal.meter)
    (by omega) X (card_le_card V) M cap
    (by
      intro y r
      rw [start_expense] at l
      exact l ((z.available u.ready L₀).trans
        (no_release u.ready (z.chain G) L₀ y)) r)
  unfold Profit at C
  unfold Balance total stock
  rw [Receiver.after]
  change _ + _ + carry p₀.reply _ + _ ≤ _ + bonus p₀.reply _
  rw [e,carry,bonus]
  omega

end Novel
end Memo
end
end FastLDMI.Blocking.Route.Pipe

