import FastLDMI.Blocking.Pipe.BidFlow

/-! The input prefix is selected dynamically by the first winning terminal comparison. Its length and all skipped dark bids agree with the certified scan. -/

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

variable {cap : ℕ} {hs : List (Finset I)} {loads : List Census}
    {qend : d.Queue} {lower : Assembly I (Mail X I K)}

variable {D₀ : Type} {bids : List (Bid D₀ I K)} {out : Ending D₀ d}
    {stamp : ℕ → X} {bid : Bid D₀ I K} {u₀ u₁ : d.Queue}

theorem trigger (v : Scan o S L stamp d u₀ φ bids out) :
    Served out.winner.isSome (taken out) bids ∧
    (out.winner.isSome = true → taken out ≠ []) ∧
    ∃ ms, out.next.log = u₀.log ++ ms ∧
      Row (openPair o L stamp) (u₀.serial,none) (taken out) ms out.winner.isSome
        (sourceBill (taken out).length) := by
  induction v with
  | stop =>
    exact ⟨⟨⟨[],rfl⟩,fun _ => rfl⟩,by intro h;contradiction,[],
      (List.append_nil _).symm,.wait rfl⟩
  | @success s φ q qs v plan R g =>
    cases g with
    | send h k =>
      let m : Mail X I K := ⟨s.serial,none,stamp s.serial,q.x,q.y⟩
      refine ⟨⟨⟨qs,rfl⟩,by intro e;contradiction⟩,fun _ => List.cons_ne_nil _ _,[m],k.1,?_⟩
      change Row (openPair o L stamp) (s.serial,none) [q] [m] true (sourceBill 1)
      rw [source_bill]
      have z : (Bill.tick (I:=I)).join (sourceBill 0) = (Pulse.mk (some m) none false).bill :=
        by simp [Bill.tick,Bill.join,sourceBill,Pulse.bill]
      rw [z]
      exact .take (f:=fun b => (s.serial,some b)) rfl
        (.hit (t:=(s.serial+1,none)) (e:=⟨some m,none,false⟩)
          (by simp [openPair,h,m]) rfl)
  | @pass s φ q qs v W R t g r ih =>
    obtain ⟨⟨⟨u,x⟩,y⟩,_,ms,z,l⟩ := ih
    change Served t.winner.isSome (q::taken t) (q::qs) ∧
      (t.winner.isSome = true → q::taken t ≠ []) ∧
      ∃ ns, t.next.log = s.log ++ ns ∧
        Row (openPair o L stamp) (s.serial,none) (q::taken t) ns t.winner.isSome
          (sourceBill (q::taken t).length)
    refine ⟨⟨⟨u,congrArg (List.cons q) x⟩,fun w => congrArg (List.cons q) (y w)⟩,
      fun _ => List.cons_ne_nil _ _,?_⟩
    rw [List.length_cons,source_bill]
    cases g with
    | dark h =>
      exact ⟨ms,z,.take (f:=fun b => (s.serial,some b)) rfl
        (.give (e:=pause) (by simp [openPair,h]) l)⟩
    | send h k =>
      let m : Mail X I K := ⟨s.serial,none,stamp s.serial,q.x,q.y⟩
      have e : v.log = s.log ++ [m] := k.1
      have f : v.serial = s.serial+1 := by simp [Journal.serial,e]
      rw [f] at l
      exact ⟨m::ms,by rw [z,e,List.append_assoc];rfl,.take
        (f:=fun b => (s.serial,some b)) rfl
        (.give (e:=⟨some m,none,false⟩) (by simp [openPair,h,m]) l)⟩

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
