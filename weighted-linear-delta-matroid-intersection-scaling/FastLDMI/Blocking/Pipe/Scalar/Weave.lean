import FastLDMI.Blocking.Pipe.Scalar.Reading

/-! Coupling the parser with both drivers of one slab. -/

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
def bookState (b : FullReceiver X Y I K) : RecordState I X K := (b.tape.book,b.truth)

theorem admit_book :
    PacketLog.admit q₀.book a₁ x = (q₀.admit a₁ x).book := by
  simp only [PacketLog.admit,Tape.admit]
  split <;> rfl

theorem packet_book :
    PacketLog.putPacket q₀.book j = (j.start q₀).book := by
  rw [PacketLog.putPacket,admit_book,admit_book];rfl

def Weave (A : I → I → K) (S L : Finset I) (c : Machine I X)
    (mode : Bool) (b : FullReceiver X Y I K)
    (qs : List (Packet I X K)) (a : FullArrival X Y I K) (st : List (Stroke I X K)) :=
  ∀ F₀, ∃ F₁ cgs da ys,
    Fragment (cart (inspect (block c.H A) (L \ S) c)) (Conveyor.front b) qs cgs
      (wins a.reply) (Conveyor.front a.final) da ∧
    Leg (dropB mode A S L c) (creditMark A L c) (F₀,rear b) cgs ys
      (wins a.reply) (F₁,rear a.final) st ∧
    logB a.final = logB b ++ ys

theorem Weave.grow (h : Weave A S L c mode b [j] a st₀)
    (w : wins a.reply = false) (k : Weave A S L c mode a.final qs a' st₁) :
    Weave A S L c mode b (j::qs) (a.cont a') (st₀++st₁) := by
  intro F
  obtain ⟨G,x,f,y,m,r,e⟩ := h F
  obtain ⟨H,z,g,u,n,t,v⟩ := k G
  rw [w] at m r
  exact ⟨H,x++z,_,y++u,Ride.more m n,r.chain t,by change logB a'.final = _; rw [v,e,List.append_assoc]⟩

theorem weave_skip (h : Scheme (L \ S) c.H b.forecast A)
    (g : b.gate j.a = b.gate j.b) :
    Weave A S L c mode b [j] (b.skip j) [.issue j false] := by
  intro F
  obtain ⟨a,l,x,d,v⟩ := sent_skip (A:=block c.H A) (c:=c) (T:=L \ S) (φ:=b.forecast) g
  have r : Stitch mode A S L c (rear b) (rear (b.skip j).final)
      [.item j false] (logB b) (logB (b.skip j).final) false [.issue j false] := by
    simp only [rear,logB,Receiver.skip,trim_start,packet_number,wins]
    exact Stitch.input (get:=ingest b.forecast (trim b.tape)) (tk:=.item j false)
      rfl Stitch.stay
  obtain ⟨_,q,e⟩ := r
  obtain ⟨G,k⟩ := TraceB.packet (F₀:=F) (sz:=[]) h (by simp) q
  exact ⟨G,_,_,_,l,k,e⟩

end Scalar
end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
