import FastLDMI.Blocking.Pipe.PostPaid

/-! Seven ordinary channels per slab including explicit dispatch stages on both sides of the B driver. The outer two bid channels and bottom stage are independent of the slab count. -/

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

variable {quota : ℕ} {b₄ b₅ : Spool.Bill I}

def carrier (mode : Bool) (A : I → I → K) (S L : Finset I) (c : Machine I X)
    (μ : List X) (p : Ports X) (lower : Assembly I (Mail X I K)) :=
  let T := L \ S
  mount (unpack p c S L) none
    (mount (cart (inspect (block c.H A) T c)) (frontStart c)
      (deliver (preA c T) (preB c T)
        (mount (dropB mode A S L c) (∅,rearStart c A T μ)
          (deliver (postA c T) (postB c T) lower))))

def convoy (mode : Bool) (A : I → I → K) (S : Finset I) (c : Machine I X)
    (μ : List X) (p : Ports X) (L : Finset I) :
    List (Finset I) → Assembly I (Mail X I K)
  | [] => sourceTest c.row S
  | H::hs => carrier mode A S L (c.slab H) μ p
      (convoy mode A S c μ p (L \ H) hs)

def traffic (mode : Bool) (A : I → I → K) (S : Finset I) (c : Machine I X)
    (μ : List X) (p : Ports X) (L : Finset I) (hs : List (Finset I))
    (stamp : ℕ → X) : Assembly I (Bid D₀ I K) :=
  mount (terminalStream I K D₀) none
    (mount (openPair c.row L stamp) (0,none) (convoy mode A S c μ p L hs))

theorem convoy_depth (hs : List (Finset I)) :
    (convoy mode A S c μ p L hs).clock = 7 * hs.length + 1 := by
  induction hs generalizing L with
  | nil => rfl
  | cons H hs ih =>
    change (convoy mode A S c μ p (L \ H) hs).clock + 7 = _
    rw [ih,List.length_cons];omega

theorem traffic_depth :
    (traffic (D₀:=D₀) mode A S c μ p L hs stamp).clock = 7*hs.length+3 := by
  change (convoy mode A S c μ p L hs).clock + 2 = _
  rw [convoy_depth]

theorem moderately (v : Moderated mode U (da.join db) n f₀)
    (l : Moderated mode U b₄ (4*n₀) 0) (q : n₀ ≤ da.ticks)
    (r : Moderated mode U b₅ (4*n₁) 0) (w : n₁ ≤ db.ticks) :
    Moderated mode U (da.join (b₄.join (db.join b₅))) (5*n) f₀ := by
  have t := v.add (l.add r (Subset.refl _)) (Subset.refl _)
  rw [Bill.join, Bill.join, Bill.join] at t ⊢
  have k := t.known
  have y := t.ticks
  have x := t.full
  refine ⟨?_,?_,?_⟩
  · simp only [union_assoc,union_left_comm,union_comm] at k ⊢
    exact k
  · have b := v.ticks
    simp only [Bill.join] at b y ⊢
    omega
  simp only [Bill.join,Nat.add_zero,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] at x ⊢
  exact x

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
