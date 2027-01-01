import FastLDMI.Blocking.Pipe.ShieldVisit

/-! Between packets, every later external name stays untouched unless explicitly admitted. -/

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

theorem Compare.shield (g : Deck.Good A S L c.H okay step)
    (ctx : Context A S L c φ ψ) (p : Compare A S L c step φ ψ s₀ q p₀)
    (u : Ready A S L c okay s₀) (j : Supplied A S L c φ s₀ q)
    (n : units q.tree ≤ s₀.spare.length) : Shield s₀ p₀.next := by
  cases p with
  | skip w => apply Shield.seal;exact w.shield
  | flat _ _ w => apply Shield.seal;exact w.shield
  | win _ e x d _ =>
    have b := j.division e
    obtain ⟨y,t,m⟩ := b.open u ctx x
    apply Shield.seal
    have p := d.shield g ctx y m (room_one e n t)
    exact Shield.chain (.write x) p
  | cont _ e x d r o =>
    have b := j.division e
    obtain ⟨y,t,m⟩ := b.open u ctx x
    have u₁ := room_one e n t
    have z := d.valid g ctx y m u₁
    have pf := Report.toVerified z
    have i := Initial.next u ctx j b z t r
    have u₂ := room_two e n t pf.growth
    apply Shield.seal
    apply Shield.confirm
    have p := (d.shield g ctx y m u₁).chain (o.shield g ctx pf.post i u₂)
    exact Shield.chain (.write x) p

theorem Receive.shield (g : Deck.Good A S L c.H okay step)
    (u : Receptive A S L c okay b) (v : Admissible c S L F b.tape j)
    (n : roomFor c (L \ S) b ≤ b.tape.spare.length)
    (a₀ : Receive A S L c step b j a) :
    Shield (j.start b.tape) a.final.tape ∧ Stage (j.start b.tape) a.final.tape a.scheduled := by
  cases a₀ with
  | skip => exact ⟨.refl,.refl⟩
  | call _ q p =>
    have t := p.valid g u.context (v.activate u.ready).1 (v.prepare u q) (fits u q n)
    rw [Receiver.after]
    exact ⟨p.shield g u.context (v.activate u.ready).1 (v.prepare u q) (fits u q n),
      (Report.toVerified t).growth⟩

end Memo
end
end FastLDMI.Blocking.Route.Pipe
