import FastLDMI.Blocking.Pipe.Cascade

/-! A record of the actual, non-totalized computation of one layer and the next channel state. -/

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

variable {service : Sink X (Receiver X I K Y) I K}
    {a₀ a₁ a₂ : Arrival X I K Y}
    {src dst : Journal X (Receiver X I K Y) I K}

variable {d u : Link X I K} {cap width depth : ℕ}
    {endq : d.Queue} {hs : List (Finset I)}

variable {result : Journal X (Receiver X I K d.Queue) I K} {r₀ : Arrival X I K d.Queue}
    {rs₀ : List (Arrival X I K d.Queue)}

abbrev startAt (c : Machine I X) (A : I → I → K) (S L : Finset I)
    (d : Link X I K) (μ : List X) := c.launch (L \ S) A d.first μ

structure Shipment (A : I → I → K) (S L U : Finset I) (c : Machine I X)
    (μ : List X) (p : Ports X) (width : ℕ) (d : Link X I K)
    (result : Journal X (Receiver X I K d.Queue) I K) (R : Finset I) (win : Bool)
    (ys : List (Arrival X I K d.Queue)) (a : Arrival X I K d.Queue) : Prop where
  trace : Transcript (d.push A S L c μ p).child Journal.serial
    (d.push A S L c μ p).first result.log result R win
  input : Inflow c A S L U width (startAt c A S L d μ).tape (readMail p c S L result.log)
  ran : Stream A S L c d.child (startAt c A S L d μ) (readMail p c S L result.log) ys a
  same : a.final = result.state
  charged : a.paid ⊆ R
  ended : wins a.reply = win

theorem Feed.ship (l : Seeded A S L c cap μ)
    (w : Wiring c (L \ S) μ (serialBudget cap) p)
    (g : SoundSink A S (L \ c.H) d.sink)
    (e : Feed A S L U c μ cap width (d.push A S L c μ p) result R win)
    (h : 2 * U.card + width ≤ cap) :
    ∃ ys a, Shipment A S L U c μ p width d result R win ys a := by
  have b := Link.push_service g w serialBudget_two l
  obtain ⟨ms,t⟩ := e.history.transcript Journal.serial
  have y : result.log = ms := t.log
  subst ms
  obtain ⟨Z,f⟩ := t.mailroom b.toSoundSink w l.scheme.later e.contract e.labels e.length
  have v := f.inflow e.active.1 (d:=d.first)
  have z := v.budget.trans h
  have t₀ := l.start (okay:=fun _ : d.Queue => True) (y₀:=d.first) trivial
  have n := l.ready (A:=A) (y₀:=d.first) ((card_le_card labels_mono).trans z)
  obtain ⟨ys,a,r,u,a₀,j⟩ := t.replay g.logged b t₀ v.consistent n z
  exact ⟨_,_,t,v,r,u,a₀,j⟩

end Memo
end
end FastLDMI.Blocking.Route.Pipe
