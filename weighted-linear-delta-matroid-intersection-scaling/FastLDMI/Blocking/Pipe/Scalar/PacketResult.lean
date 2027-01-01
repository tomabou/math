import FastLDMI.Blocking.Pipe.Scalar.Weave

/-! The recovered mask and palette after a packet coincide with the receiver state on both exits. -/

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
theorem weave_play (h : Scheme (L \ S) c.H b.forecast A)
    (g : b.gate j.a ≠ b.gate j.b)
    (z : Lane.Ask c.row (L \ S) c.H b.forecast A j.x j.y tree
      (cluster (L \ S) b.forecast tree.visited))
    (t : Screened tree sz (wins notice.reply) tree.visited)
    (w : Stitch mode A S L c (.start ⟨b.forecast,.root j,.stop⟩ (trim (j.start b.tape)))
      (.back b.forecast (trim notice.next) .stop tree.visited) sz
      (j.start b.tape).child.log notice.next.child.log (wins notice.reply) st) :
    Weave A S L c mode b [j] (b.advance (L \ S) j tree notice) (.issue j true :: st) := by
  intro F
  have u := z.here h
  have o := sent_active g (echo_ask h z) t
  obtain ⟨a,j₀,_,_,_⟩ := advance_cart (A:=A) (b:=b) (notice:=notice) o
  rw [packet_number,trim_start] at w
  have l := w.next (dst:=rear (b.advance (L \ S) j tree notice).final) (by
    cases notice with
    | mk s r p n => cases r <;> intro v
                    · rfl
                    · contradiction)
  have d : logB (b.advance (L \ S) j tree notice).final = notice.next.child.log := by
    cases notice with
    | mk s r p n => cases r <;> rfl
  have x := Stitch.input (src:=rear b) (get:=ingest b.forecast (trim b.tape))
    (tk:=.item j true) rfl l
  obtain ⟨_,q,e⟩ := x
  obtain ⟨G,k⟩ := TraceB.packet (F₀:=F) h (t.honest (u.trans h.later)) q
  exact ⟨G,_,_,_,j₀,k,d.trans e⟩

theorem packet_result (h : Scheme (L \ S) c.H b.forecast A)
    (x : Receive A S L c (logged sink) b j a) (mode : Bool) :
    ∃ d : PacketLog I X K, d.valid ∧
      d.eval A (L \ S) L c.ord (bookState b) = (bookState a.final,a.reply) ∧
      Ribbon sink b.tape.child a.final.tape.child d.answers ∧
      Weave A S L c mode b [j] a d.strokes := by
  cases x with
  | skip g =>
    refine ⟨.skip j,trivial,?_,?_,weave_skip h g⟩
    · simp only [PacketLog.eval,bookState,packet_book]
      rfl
    · change Ribbon sink _ (j.start b.tape).child []
      rw [packet_number];exact .empty
  | @call tree p g ask v =>
    obtain ⟨d,t,m,f,r,u,s,w⟩ := compare_log v mode .stop
    refine ⟨.play j d,t,?_,?_,weave_play h g ask s w⟩
    · simp only [PacketLog.eval,bookState,packet_book,f,PacketLog.repaint,answerOf,Receiver.advance]
      cases p.reply <;> rfl
    · rw [packet_number] at r
      simp only [Receiver.advance,PacketLog.answers]
      cases p.reply <;> exact r

end Scalar
end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
