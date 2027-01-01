import FastLDMI.Blocking.Pipe.FinishScan

/-! Mailbox normalization precedes processor A. A blank left input produces no packet and cannot be the message at which a success is reported. -/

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

def unpack (p : Ports X) (c : Machine I X) (S L : Finset I) :
    Spool.Driver I (Mail X I K) (Packet I X K) (Option (Mail X I K))
  | none => .need some
  | some j =>
    if spot c.row L j.x = none then .give pause none
    else .give ⟨some (j.pack p c (L \ S)),none,false⟩ none

theorem proc_live {u v : Receiver X I K Y} {r : Reply I K}
    (h : Procedure A S L c okay step u j v r R) (w : wins r = true) :
    spot c.row L j.x ≠ none := by
  cases h with
  | quiet => contradiction
  | real e => exact e

theorem live_message {u v : (d.push A S L c μ p).Queue}
    (g : (d.push A S L c μ p).child u tag e x y v (.win plan) R) :
    spot c.row L x ≠ none := by
  obtain ⟨_,f⟩ := g
  change extendProcedure A S L c (fun _ => True) d.child p _ _ _ _ _ _ at f
  rcases f with q|⟨_,_,w,q⟩
  · exact proc_live q rfl
  exact proc_live q rfl

theorem unpack_scan {u v : (d.push A S L c μ p).Queue}
    (g : Transcript (d.push A S L c μ p).child Journal.serial u letters v R hit) :
    Row (unpack p c S L) none letters (readMail p c S L letters) hit
      (sourceBill letters.length) := by
  induction g with
  | stop => exact .wait rfl
  | @won u v t a x y plan R h =>
    have e := live_message (d:=d) (u:=u) (v:=v) (c:=c) (p:=p) (μ:=μ)
      (A:=A) (S:=S) (L:=L) h
    let j : Mail X I K := ⟨u.serial,t,a,x,y⟩
    change Row _ _ [j] _ _ _
    have r : spot c.row L j.x ≠ none := e
    rw [List.length_singleton,source_bill,readMail_cons,if_neg r]
    have z : (Bill.tick (I:=I)).join (sourceBill 0) =
        (Pulse.mk (some (j.pack p c (L \ S))) none false).bill :=
      by simp [Bill.tick,Bill.join,sourceBill,Pulse.bill]
    rw [z]
    exact .take (f:=some) rfl (.hit (t:=none) (e:=⟨some (j.pack p c (L \ S)),none,false⟩)
      (by simp [unpack,r]) rfl)
  | @pass u v w t a x y W R ms U z h k ih =>
    let j : Mail X I K := ⟨u.serial,t,a,x,y⟩
    change Row _ _ (j::ms) _ _ _
    rw [List.length_cons,source_bill,readMail_cons]
    split
    · next e =>
      change spot c.row L j.x = none at e
      exact .take (f:=some) rfl (.give (e:=pause) (by simp [unpack,e]) ih)
    next e =>
      change spot c.row L j.x ≠ none at e
      exact .take (f:=some) rfl (.give (e:=⟨some (j.pack p c (L \ S)),none,false⟩)
        (by simp [unpack,e]) ih)
  | pad _ _ ih => exact ih

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
