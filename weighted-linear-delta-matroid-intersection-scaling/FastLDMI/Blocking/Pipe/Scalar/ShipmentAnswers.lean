import FastLDMI.Blocking.Pipe.Scalar.Synchronize

/-! A shipment reconstructs exactly its incoming response queue. -/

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

variable {j : Packet I X K} {z₀ z₁ : X → X}
    {sl : Lane I K} {tree : Lane.Tree I}

open Spool
namespace Conveyor


variable {sz sz₁ sz₂ : List (Chit I X K)} {hit : Bool}

variable {m m₁ m₂ : ActiveTape X I K} {q₀ q₁ q₂ q₃ : FullTape X Y I K}
    {a₀ a₁' a₂' : FullNotice X Y I K} {sink : Sink X Y I K}
    {J₀ J₁ J₂ : Journal X Y I K} {n : ℕ}

variable {parent : TaskB I X K} {scene : Face I X K} {trail : TrailB I X K}
    {hook : Hook I X K} {mode skip : Bool} {loan : Option (X × X)}
    {src dst via : Cursor I X K} {gas : Spool.Bill I}
    {letters : List (Mail X I K)} {drv : DriveB I X K}

variable {o₀ o₁ o₂ : List (Mail X I K)} {n₀ n₁ n₂ f₀ f₁ f₂ : ℕ}

variable {listed : Finset X} {δ : Deck I X} {b₃ : Memo X I K}
    {letter : Mail X I K}

variable {notice notice₀ notice₁ notice₂ : FullNotice X Y I K}

variable {right left : Face I X K}

variable {F₀ F₁ : Finset I}

variable {tk : Chit I X K} {cgs cgs₁ cgs₂ : List (Cargo I (Chit I X K))}
    {ep : Pulse I (Mail X I K)} {get : Chit I X K → Cursor I X K}
    {b b' : FullReceiver X Y I K} {a a' : FullArrival X Y I K}
    {qs : List (Packet I X K)} {rs : List (FullArrival X Y I K)}
    {da db : Spool.Bill I}

namespace Scalar
variable [Fintype X] {w : Zone I X K}
variable {st st₀ st₁ st₂ : List (Stroke I X K)} {out₀ out₁ out₂ : List (Reply I K)}
    {events : List (StageEvent I (Chit I X K) (Mail X I K) (Cursor I X K))}
    {word₀ word₁ word₂ : List (Mail X I K)}
variable {r₀ r₁ r₂ : Reply I K} {path path' : PathLog I X K}
    {flat : FlatLog I X K} {duel duel' : DuelLog I X K}
    {sides : Sides I}
variable {s₁' s₂' : Sides I} {data : ForkData I X K}
variable {ps ps₀ ps₁ : List (PacketLog I X K)} {issue : PacketLog I X K}
variable {port : Ports X} {service : Sink X (Receiver X I K Y) I K}
    {ac : Arrival X I K Y} {ys : List (Arrival X I K Y)}
    {first last : Journal X (Receiver X I K Y) I K}
    {cap width : ℕ} {lower : Memo.Link X I K}
    {result : Journal X (Receiver X I K lower.Queue) I K}
    {ans₀ : Arrival X I K lower.Queue} {rs' : List (Arrival X I K lower.Queue)}
variable {F : Finset X}
theorem shipment_answers (l : Seeded A S L c cap μ)
    (w : Wiring c (L \ S) μ (serialBudget cap) port)
    (g : SoundSink A S (L \ c.H) lower.sink)
    (z : Memo.Shipment A S L U c μ port width lower result R hit rs' ans₀)
    (h : 2 * U.card + width ≤ cap) :
    Ribbon (lower.push A S L c μ port).sink (lower.push A S L c μ port).first result
      (fill (result.log.map (liveBit c L)) (rs'.map Arrival.reply)) := by
  have v := z.input
  have a := v.budget.trans h
  have t := l.start (okay:=fun _ : lower.Queue => True) (y₀:=lower.first) trivial
  have n := l.ready (A:=A) (y₀:=lower.first) ((card_le_card labels_mono).trans a)
  exact synchronize g.logged g.unique.logged (Link.push_service g w serialBudget_two l)
    z.trace t v.consistent n a z.ran

def sourceQueue (o : Arms.Dag.Order I) (S : Finset I) (ms : List (Mail X I K)) :=
  ms.map fun m => source o S m.y m.x

theorem terminal_answers {u v : (Memo.Link.bottom (K:=K) (X:=X) o S).Queue}
    (g : Transcript (Memo.Link.bottom o S).child Journal.serial u letters v R hit) :
    Ribbon (Memo.Link.bottom o S).sink u v (sourceQueue o S letters) := by
  induction g with
  | stop => exact .empty
  | @won u v t a x y plan R h =>
    have p : Reply.win plan = source o S y x := h.2.2.1
    simp only [sourceQueue,List.map_cons,List.map_nil,← p]
    exact .one h
  | @pass u v w t a x y W R ms U z h k ih =>
    have p : Reply.loss W = source o S y x := h.2.2.1
    simp only [sourceQueue,List.map_cons,← p]
    exact .more h ih
  | pad _ _ ih => exact ih

end Scalar
end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
