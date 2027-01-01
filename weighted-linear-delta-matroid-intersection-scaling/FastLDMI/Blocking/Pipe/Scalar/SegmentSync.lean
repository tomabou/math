import FastLDMI.Blocking.Pipe.Scalar.StripSegment

/-! Aligning a charged replay layer with its shipment. This step uses uniqueness of the child reply queue. -/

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
variable {base : Assembly I (Mail X I K)} {s : Sheet base.stack}
    {hs : List (Finset I)} {finish : lower.Queue} {quota : ℕ}
theorem segment_sync (w : Zone I X K)
    (g : Seeded w.matrix w.sources w.live w.plan cap μ)
    (wires : Wiring w.plan w.T μ (serialBudget cap) w.ports)
    (v : SoundSink w.matrix w.sources (w.live \ w.H) lower.sink)
    (f : Covered w.plan.base w.T U R)
    (z : Memo.Shipment w.matrix w.sources w.live U w.plan μ w.ports width lower
      result R hit rs' ans₀)
    (h : 2 * U.card + width ≤ cap)
    (l : Roll base ans₀.final.tape.child.log hit s)
    (ans : Ribbon lower.sink lower.first ans₀.final.tape.child out₀) :
    ∃ r out₁, Roll (segment w μ base) result.log hit r ∧
      (stripLayer w μ base r).2 = s ∧ LayerAnswer w (stripLayer w μ base r).1 out₀ out₁ ∧
      Ribbon (lower.push w.matrix w.sources w.live w.plan μ w.ports).sink
        (lower.push w.matrix w.sources w.live w.plan μ w.ports).first result out₁ := by
  obtain ⟨ps,a,t,k,j⟩ := queue_result (A:=w.matrix) (c:=w.plan)
    (b:=startAt w.plan w.matrix w.sources w.live lower μ)
    (sink:=lower.sink) ⟨g.scheme,fun _ _ m => m⟩ z.ran (f.mono z.charged) w.flag
  obtain ⟨_,_,_,_,_,req,b,y⟩ := j.rows rfl z.ended
  have c := unpack_scan (d:=lower) (c:=w.plan) (p:=w.ports) (μ:=μ)
    (A:=w.matrix) (S:=w.sources) (L:=w.live)
    (u:=(lower.push w.matrix w.sources w.live w.plan μ w.ports).first) (v:=result) z.trace
  obtain ⟨r,u,q,p,m⟩ := segment_from_log w μ g.scheme g.order c req b l
  have t' : readPackets w ps =
      (bookState ans₀.final,rs'.map Arrival.reply) := t
  refine ⟨r,_,u,q,⟨ps,⟨a,(m.trans y).symm,k.unique v.unique ans⟩,?_⟩,
    shipment_answers g wires v z h⟩
  rw [p,t']

end Scalar
end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
