import FastLDMI.Blocking.Pipe.Assembly

/-! Two verified forward rows on a shipment, ending with exactly the child's transcript. All requested ordinary columns belong to the invoice set fixed from the original answer. -/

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

variable {b b' : FullReceiver X Y I K} {a a' : FullArrival X Y I K}
    {qs : List (Packet I X K)} {rs : List (FullArrival X Y I K)}
    {da db : Spool.Bill I}

variable {d : Link X I K} {p : Ports X} {width : ℕ}
    {result : Journal X (Receiver X I K d.Queue) I K}
    {rs' : List (Arrival X I K d.Queue)} {ans₀ : Arrival X I K d.Queue}

theorem closeA (h : Fragment (inspect (block c.H A) (L \ S) c) (front b) qs sz hit (front b') da) :
    Row (inspect (block c.H A) (L \ S) c) (front b) qs sz hit da := by
  cases hit with
  | true => exact h
  | false => exact Ride.endAt h (f:=.notify b'.forecast b'.gate) rfl

theorem closeB (h : Fragment (followB mode A S L c) (rear b) sz letters hit (rear b') db) :
    Row (followB mode A S L c) (rear b) sz letters hit db := by
  cases hit with
  | true => exact h
  | false => exact Ride.endAt h (f:=ingest b'.forecast (trim b'.tape)) rfl

structure Moderated (mode : Bool) (U : Finset I) (a : Bill I) (n f : ℕ) : Prop where
  known : a.columns ⊆ U
  ticks : a.ticks ≤ n
  full : a.full ≤ if mode then f else 0

theorem Duet.rows (h : Duet A S L c mode b qs a U)
    (z : logB b = []) (w : wins a.reply = hit)
    (f : ordinary c a.paid ⊆ U) :
    ∃ sz da db,
      Row (inspect (block c.H A) (L \ S) c) (front b) qs sz hit da ∧
      Row (followB mode A S L c) (rear b) sz (logB a.final) hit db ∧
      Moderated mode U (da.join db) (24*qs.length + 15*a.retained + 3*a.visits)
        a.retained := by
  obtain ⟨sz,d,u,k,l,m,n,ys,g,v,e,r,j,o⟩ := h
  rw [z,List.nil_append] at e
  rw [w] at u v
  refine ⟨sz,d,g,closeA u,?_,union_subset k (r.trans f),?_,?_⟩
  · rw [e];exact closeB v
  · simp only [Bill.join];omega
  simp only [Bill.join,l,Nat.zero_add]
  exact o

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
