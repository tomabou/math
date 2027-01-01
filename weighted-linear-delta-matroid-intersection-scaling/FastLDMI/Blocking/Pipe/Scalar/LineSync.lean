import FastLDMI.Blocking.Pipe.Scalar.SegmentSync

/-! End-to-end synchronization for the slab stack. The proof follows the actual root-to-source causal cutoff. -/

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
theorem line_sync (w : Zone I X K)
    (g : Cascade w.matrix w.sources w.plan μ w.ports cap L hs lower)
    (e : Feed w.matrix w.sources L U w.plan μ quota width lower finish R hit)
    (h : 2 * U.card + width + hs.length ≤ quota) (z : quota ≤ cap) :
    ∃ s out, Roll (line w μ L hs) finish.log hit s ∧
      Unrolled w L hs (stripLine w μ L hs s) out ∧ Ribbon lower.sink lower.first finish out := by
  induction g generalizing U width R hit with
  | bottom h₀ =>
    obtain ⟨ms,t⟩ := e.history.transcript Journal.serial
    have y : finish.log = ms := t.log
    subst ms
    obtain ⟨_,v,u⟩ := strip_bottom w (terminal_rows t) μ w.sources
    exact ⟨_,_,v,u,terminal_answers t⟩
  | @push L H hs d v wires g ih =>
    rw [List.length_cons] at h
    have l : 2 * U.card + width ≤ quota := by omega
    have u := e.congr (c':=w.plan.slab H) rfl rfl
    obtain ⟨ys,a,m⟩ := (u.extend z).ship v wires g.sound (l.trans z)
    have r := m.limit v g.sound u l z
    have t := (m.down v g.sound u.active u.paid (l.trans z)).congr (c':=w.plan) rfl rfl
    have back : Feed w.matrix w.sources (L \ H) (U \ H) w.plan μ quota (grown U H width) d
        a.final.tape.child a.paid hit :=
      ⟨t.active,t.paid,t.history,t.contract,t.labels,r.1.2.2.2.2⟩
    obtain ⟨s,out,p,y,b⟩ := ih back (grown_le h)
    obtain ⟨s',out',k,q,n,f⟩ := segment_sync ((w.atLive L).slab H) v wires
      g.sound u.paid m (l.trans z) p b
    refine ⟨s',out',k,?_,f⟩
    rw [stripLine]
    rw [q]
    exact .more y n

end Scalar
end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
