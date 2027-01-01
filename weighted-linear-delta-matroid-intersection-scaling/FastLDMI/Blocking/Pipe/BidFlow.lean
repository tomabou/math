import FastLDMI.Blocking.Pipe.TowerRows

/-! The first driver marks each terminal pair before its numerical vectors are needed. The second driver inspects the now available values and sends at most one comparison. -/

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

def terminalStream (I K D : Type) :
    Driver I (Bid D I K) (Bid D I K) (Option (Bid D I K))
  | none => .need some
  | some b => .give ⟨some b,none,true⟩ none

def openPair (o : Arms.Dag.Order I) (L : Finset I) (stamp : ℕ → X) :
    Driver I (Bid D₀ I K) (Mail X I K) (ℕ × Option (Bid D₀ I K))
  | (n,none) => .need (fun b => (n,some b))
  | (n,some b) =>
    if spot o L b.y = none then .give pause (n,none)
    else .give ⟨some ⟨n,none,stamp n,b.x,b.y⟩,none,false⟩ (n+1,none)

def markedBill (n : ℕ) : Bill I := ⟨2*n,n,∅⟩

def taken (out : Ending D₀ d) := out.failed ++ out.winner.toList.map Hit.request

theorem taken_length : (taken out).length = out.size := by simp [taken,Ending.size]

theorem all_marked (g : hit = true → bids ≠ []) :
    Row (terminalStream I K D₀) none bids bids hit (markedBill bids.length) := by
  induction bids with
  | nil =>
    cases hit with
    | false => exact .wait rfl
    | true => exact (g rfl rfl).elim
  | cons b bs ih =>
    have z : markedBill (I:=I) (b::bs).length =
        Bill.tick.join ((Pulse.mk (some b) none true).bill.join (markedBill bs.length)) := by
      simp [Bill.tick,markedBill,Bill.join,Pulse.bill]
      omega
    rw [z]
    refine .take (f:=some) rfl ?_
    by_cases e : hit = true ∧ bs = []
    · obtain ⟨rfl,rfl⟩ := e
      have w : markedBill (I:=I) 0 = .empty := rfl
      rw [List.length_nil,w,Bill.join_empty]
      exact .hit (t:=none) (e:=⟨some b,none,true⟩) rfl rfl
    exact .give (e:=⟨some b,none,true⟩) rfl (ih (fun k v => e ⟨k,v⟩))

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
