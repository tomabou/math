import FastLDMI.Blocking.Pipe.Duet

/-! Suppression still consumes a single control notification. A productive request updates the two independently stored palettes only after the projected subtree is finished. -/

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
omit [Fintype I]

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

variable {b b' : FullReceiver X Y I K} {a a' : FullArrival X Y I K}
    {qs : List (Packet I X K)} {rs : List (FullArrival X Y I K)}
    {da db : Spool.Bill I}

theorem start_admit : (q₀.admit a₁ x).child = q₀.child := by
  unfold Tape.admit;split <;> rfl

theorem packet_number : (j.start q₀).child = q₀.child := by
  simp [Packet.start,start_admit]

theorem gate_duet (q : b.gate j.a = b.gate j.b) :
    Duet A S L c mode b [j] (b.skip j) U := by
  obtain ⟨a,h,x,d,v⟩ := offer_skip (A:=block c.H A) (c:=c) (T:=L \ S) (φ:=b.forecast) q
  refine ⟨[.item j false],a,h,?_,d,v,le_rfl,?_⟩
  · simp [x]
  simp only [rear,logB,Receiver.skip,trim_start,packet_number,wins]
  exact (Pass.peek (p:=ingest b.forecast (trim b.tape)) (u:=.item j false)
    (drv:=followB mode A S L c) (src:=.idle b.forecast (trim b.tape)) rfl
    (Pass.stay (R:=∅))).relax (Subset.refl _) (by simp) le_rfl

theorem advance_front (h : Offered (block c.H A) (L \ S) c b.forecast b.gate j sz
    (wins notice.reply) (over (L \ S) b.forecast tree.visited) (fuse b.gate j.a j.b)) :
    ∃ a, Fragment (inspect (block c.H A) (L \ S) c) (front b) [j] sz (wins notice.reply)
      (front (b.advance (L \ S) j tree notice).final) a ∧
      a.columns = demands (toll b.forecast) sz ∧ a.full = 0 ∧ a.ticks ≤ 1+3*sz.length := by
  cases notice with
  | mk s r p n => cases r <;> exact h

theorem advance_rear
    (w : Pass (followB mode A S L c) mode c
      (.start ⟨b.forecast,.root j,.stop⟩ (trim (j.start b.tape)))
      (.back b.forecast (trim notice.next) .stop tree.visited)
      sz (j.start b.tape).child.log notice.next.child.log (wins notice.reply)
      notice.paid (budgetB sz notice.visits) sz.length) :
    Pass (followB mode A S L c) mode c
      (rear b) (rear (b.advance (L \ S) j tree notice).final)
      (.item j true :: sz) (logB b) (logB (b.advance (L \ S) j tree notice).final)
      (wins notice.reply) notice.paid (1+(budgetB sz notice.visits+1)) sz.length := by
  rw [packet_number,trim_start] at w
  have l := w.next (dst:=rear (b.advance (L \ S) j tree notice).final) (by
    cases notice with
    | mk s r p n => cases r <;> intro v
                    · rfl
                    · contradiction)
  have d : logB (b.advance (L \ S) j tree notice).final = notice.next.child.log := by
    cases notice with
    | mk s r p n => cases r <;> rfl
  rw [d]
  exact Pass.peek (p:=ingest b.forecast (trim b.tape)) (u:=.item j true) rfl l

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
