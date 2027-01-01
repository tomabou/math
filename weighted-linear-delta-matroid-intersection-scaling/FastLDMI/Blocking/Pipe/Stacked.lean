import FastLDMI.Blocking.Pipe.Trigger

/-! The complete stage stack, with charged delayed terminal loads. A successful exact trace ends at the corresponding bid of the original scan; later bids remain unexamined in that exact trace. -/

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

def pipe (mode : Bool) (A : I → I → K) (S : Finset I) (c : Machine I X)
    (μ : List X) (p : Ports X) (L : Finset I) (hs : List (Finset I))
    (stamp : ℕ → X) : Assembly I (Bid D₀ I K) :=
  mount (terminalStream I K D₀) none
    (mount (openPair c.row L stamp) (0,none) (machineB mode A S c μ p L hs))

theorem pipe_depth :
    (pipe (D₀:=D₀) mode A S c μ p L hs stamp).clock = 3*hs.length+3 := by
  change (machineB mode A S c μ p L hs).clock + 2 = _
  rw [machine_depth]

theorem stacked (z : Scan c.row S L stamp d d.first φ bids out)
    (h : Traversed A S c μ p cap L U width hs d out.next out.paid out.winner.isSome loads)
    (g : Cascade A S c μ p cap L hs d) (f : Covered c.base (L \ S) U out.paid)
    (mode : Bool) :
    ∃ a, Test (pipe mode A S c μ p L hs stamp) (taken out) out.winner.isSome a ∧
      a.columns ⊆ U ∧
      a.ticks ≤ (loads.map rowLoad).sum + 2*out.next.serial + 4*out.size ∧
      a.full ≤ out.size + (if mode then (loads.map Census.retained).sum else 0) := by
  obtain ⟨_,q,ms,e,r⟩ := trigger z
  obtain ⟨a,k,l⟩ := tower_rows h (ordered_blocks g) f mode
  have v : out.next.log = ms := e
  rw [v] at k
  have t := mount_test (all_marked q) (mount_test r k)
  refine ⟨_,t,?_,?_,?_⟩
  · simpa only [markedBill,sourceBill,Bill.join,empty_union] using l.known
  · have m := l.ticks
    simp only [markedBill,sourceBill,Bill.join,taken_length]
    omega
  simpa only [markedBill,sourceBill,Bill.join,taken_length,Nat.zero_add] using
    Nat.add_le_add_left l.full out.size

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
