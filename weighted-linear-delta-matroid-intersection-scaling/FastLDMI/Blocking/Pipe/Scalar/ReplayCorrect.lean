import FastLDMI.Blocking.Pipe.Scalar.FullSync

/-! The charged synchronous pass recovers exactly the answer of the selected logical period, with the same input cutoff and event count. -/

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
variable {D₀ : Type} {bids : List (Bid D₀ I K)} {stamp : ℕ → X}
    {out : Ending D₀ lower} {bid : Bid D₀ I K}
theorem replay_correct (w : Zone I X K) {loads : List Census}
    (g : Cascade w.matrix w.sources w.plan μ w.ports cap w.live hs lower)
    (v : Palette w.matrix w.sources w.live w.plan.base)
    (l : Sockets w.plan μ w.ports cap) (p : Stamps μ bids.length w.stamp)
    (n : 2 * Fintype.card I + 2 * bids.length + hs.length ≤ cap)
    (s : Scan w.plan.row w.sources w.live w.stamp lower lower.first w.plan.base bids out)
    (t : Timed w.flag w.plan w.matrix w.sources w.live μ w.ports cap hs w.stamp
      bids out loads gas) :
    ∃ r, Replay (stackCode w μ hs D₀) (conveyor w μ hs D₀).init
      (taken out) out.winner.isSome r ∧
      Reconstructed w hs bids (stripScript w μ hs D₀ r.value) (reportEnding out) ∧
      (stripScript w μ hs D₀ r.value).1.length + (stripScript w μ hs D₀ r.value).2.weight ≤
        gas.ticks ∧
      r.cost ≤ replayAllowance w.size (7*hs.length+3) gas.ticks := by
  have r := s.feed v l p (by omega)
  have e := s.log.2.1
  have m : Feed w.matrix w.sources w.live (invoices w.T w.plan.base out.paid) w.plan μ
      (out.volume w.T w.plan.base hs.length) (2 * out.size)
        lower out.next out.paid out.winner.isSome := by
    refine ⟨r.active,r.paid,r.history,r.contract,r.labels,?_⟩
    unfold serialBudget Ending.volume
    omega
  obtain ⟨log,⟨_,h⟩,y⟩ := full_sync w g s m le_rfl (s.storage n)
  have z := conveyor_ok (D:=D₀) w g t.executed (us:=taken out) (by simp)
  obtain ⟨x,a,k,b⟩ := replay_completes (stackCode w μ hs D₀) z
  obtain ⟨_,_,rfl⟩ := k.unique h (.id ..)
  refine ⟨x,a,y,script_weight w μ hs k,?_⟩
  change x.cost ≤ replayAllowance w.size (conveyor w μ hs D₀).clock gas.ticks at b
  rw [conveyor_depth] at b
  exact b

end Scalar
end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
