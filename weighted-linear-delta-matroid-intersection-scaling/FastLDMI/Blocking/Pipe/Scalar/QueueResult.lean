import FastLDMI.Blocking.Pipe.Scalar.PacketResult

/-! Coupling a parser run to the complete stream consumed at a slab. -/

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
theorem queue_result (h : Keeps A (L \ S) c b.forecast U)
    (v : Stream A S L c (logged sink) b qs rs a)
    (f : Covered c.base (L \ S) U a.paid) (mode : Bool) :
    ∃ ps : List (PacketLog I X K), (∀ d ∈ ps, PacketLog.valid d) ∧
      runPackets A (L \ S) L c.ord ps (bookState b) =
        (bookState a.final,rs.map Arrival.reply) ∧
      Ribbon sink b.tape.child a.final.tape.child (ps.flatMap PacketLog.answers) ∧
      Weave A S L c mode b qs a (ps.flatMap PacketLog.strokes) := by
  induction v with
  | nil =>
    refine ⟨[],by simp,rfl,.empty,?_⟩
    intro F
    exact ⟨_,_,_,_,Ride.stay,.stay,(List.append_nil _).symm⟩
  | win z =>
    obtain ⟨p,t,u,r,g⟩ := packet_result h.1 z mode
    refine ⟨[p],by simpa,?_,?_,?_⟩
    · simp only [runPackets,u,List.map_cons,List.map_nil]
    · simpa using r
    · simpa using g
  | @more b j x W qs ys q₀ k r y ih =>
    have w : wins x.reply = false := by rw [r];rfl
    obtain ⟨p,t,u,m,g⟩ := packet_result h.1 k mode
    have l := (solo h k (fun _ m => f _ (mem_union_left _ m)) mode).2 w
    obtain ⟨ps,t',u',m',g'⟩ := ih l (fun _ m => f _ (mem_union_right _ m))
    refine ⟨p::ps,List.forall_mem_cons.mpr ⟨t,t'⟩,?_,?_,?_⟩
    · rw [runPackets,u]
      simp only [u',List.map_cons];rfl
    · rw [List.flatMap_cons]
      exact m.chain m'
    · rw [List.flatMap_cons]
      exact g.grow w g'

theorem Weave.rows (h : Weave A S L c mode b qs a st)
    (z : logB b = []) (w : wins a.reply = hit) :
    ∃ cgs da db events endAt,
      Row (cart (inspect (block c.H A) (L \ S) c)) (Conveyor.front b) qs cgs hit da ∧
      Log (dropB mode A S L c) (∅,rear b) cgs (logB a.final) hit db events endAt ∧
      events.flatMap (creditMark A L c) = st := by
  obtain ⟨F,Z,da,_,l,k,g⟩ := h ∅
  rw [z,List.nil_append] at g
  rw [g,←w]
  obtain ⟨_,_,_,m,v⟩ := k.complete (by
    intro _
    exact ⟨fun z => (grant c (L \ S) F z,ingest a.final.forecast (trim a.final.tape) z.1),rfl⟩)
  refine ⟨Z,da,_,_,_,?_,m,v⟩
  generalize wins a.reply = won at l ⊢
  cases won with
  | true => exact l
  | false => exact Ride.endAt l (f:=.notify a.final.forecast a.final.gate) rfl

end Scalar
end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
