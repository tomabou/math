import FastLDMI.Blocking.Pipe.StreamDrivers

/-! The last layer performs the two-column source test and emits a stop signal only on a genuine success. -/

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

def finishScan (o : Arms.Dag.Order I) (S : Finset I) :
    Spool.Driver I (Mail X I K) Unit (Option (Mail X I K))
  | none => .need some
  | some j =>
    if wins (source o S j.y j.x)
    then .give ⟨some (),none,false⟩ none
    else .give pause none

def ending (hit : Bool) : List Unit := if hit then [()] else []

def sourceBill (n : ℕ) : Bill I := ⟨2*n,0,∅⟩

theorem source_bill (n : ℕ) :
    sourceBill (n+1) = (Bill.tick (I:=I)).join (Bill.tick.join (sourceBill n)) := by
  simp only [Bill.join,Bill.tick,sourceBill,empty_union]
  congr 1;omega

theorem finish_scan {u v : (Link.bottom (K:=K) (X:=X) o S).Queue}
    (p : Transcript (Link.bottom o S).child Journal.serial u letters v R hit) :
    Row (finishScan o S) none letters (ending hit) hit (sourceBill letters.length) := by
  induction p with
  | stop => exact .wait rfl
  | @won u v t a x y p R g =>
    have e : wins (source o S y x) = true := by rw [←g.2.2.1];rfl
    rw [List.length_singleton,source_bill]
    refine .take (f:=some) rfl ?_
    have z : (Bill.tick (I:=I)).join (sourceBill 0) =
        (Pulse.mk (some ()) none false).bill := by simp [Bill.tick,Bill.join,sourceBill,Pulse.bill]
    rw [z]
    exact Row.hit (t:=none) (by simp [finishScan,e]) rfl
  | @pass u v w t a x y W R ms U z g r ih =>
    have e : wins (source o S y x) = false := by rw [←g.2.2.1];rfl
    rw [List.length_cons,source_bill]
    exact .take (f:=some) rfl (.give (e:=pause) (by simp [finishScan,e]) ih)
  | pad _ _ ih => exact ih

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
