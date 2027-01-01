import FastLDMI.Blocking.Pipe.Tier.NovelWin

/-! A skip changes no child data. Equality also covers self-loops under the fresh pair potential. -/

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
theorem skip_paid
    (u : Receptive A S L c ok b)
    (t : Traced c (L \ S) F (journal sink) b)
    (v : Admissible c S L F b.tape j)
    (e : b.gate j.a = b.gate j.b)
    (pool : Pool c (L \ S) O F) :
    Balance r c (L \ S) O F (j.names F) b (b.skip j) (first F j) 0 := by
  have a := (v.activate u.ready).2.1
  have q := card_le_card (a.available u.ready (pool.has.trans t.active))
  have m := (u.gate.mono a.progress).eq e
  have w := Profit.trivial (j:=j) u.ready a t.active pool.has m start_demand
  unfold Profit at w
  simp only [Balance,stock,total,mass,Receiver.skip,carry,bonus,v.local u,
    start_demand,start_expense] at w ⊢
  omega

theorem call_paid
    (g : Deck.Good A S L c.H ok (logged sink))
    (u : Receptive A S L c ok b)
    (t : Traced c (L \ S) F (journal sink) b)
    (v : Admissible c S L F b.tape j)
    (z : Lane.Ask c.row (L \ S) c.H b.forecast A j.x j.y t₀
      (cluster (L \ S) b.forecast t₀.visited))
    (p : Compare A S L c (logged sink) b.forecast b.truth (j.start b.tape) (j.supply t₀) p₀)
    (n : roomFor c (L \ S) b ≤ b.tape.spare.length)
    (pool : Pool c (L \ S) O F)
    (w : r.L = L \ c.H)
    (report : Reportable c (L \ S) (j.names F) p₀.next (journal sink))
    (a : Required c F p₀.paid) :
    ∃ fee ≤ part t₀ p₀.paid,
      Tight (Conveyor.followB true A S L c) true c ⟨b.forecast,.root j,.stop⟩
        (j.start b.tape) t₀ p₀ fee ∧
      Balance r c (L \ S) O F (j.names F) b
        (b.advance (L \ S) j t₀ p₀) (first F j) fee := by
  have q := v.prepare u z
  have f := v.supply (t₀:=t₀) u t a
  have e := fits u z n
  cases d : p₀.reply with
  | win => exact win_paid g u t v q p f d e pool report
  | loss => exact loss_paid g u t v q p f d e pool w report

end Novel
end Memo
end
end FastLDMI.Blocking.Route.Pipe

