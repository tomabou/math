import FastLDMI.Blocking.Pipe.PackScan

/-! A concrete stack is assembled solely from the frozen table and its public dimensions. Each slab contributes three suspended drivers in front of the source test. -/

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

structure Assembly (I A : Type) where
  State : Type
  stack : Tower I A State
  init : State

def mount {U V T : Type} (drv : Spool.Driver I U V T) (start : T)
    (lower : Assembly I V) : Assembly I U :=
  ⟨T × lower.State,.layer drv lower.stack,(start,lower.init)⟩

def Test (w : Assembly I Y) (vs : List Y) (hit : Bool) (a : Bill I) :=
  Spool.Exact w.stack w.init vs hit a

theorem mount_test {U V T : Type} {drv : Spool.Driver I U V T} {start : T}
    {lower : Assembly I V} {xs : List U} {ys : List V} (x : Row drv start xs ys hit da)
    (y : Test lower ys hit db) :
    Test (mount drv start lower) xs hit (da.join db) :=
  Spool.Link.through x y

abbrev Assembly.clock (w : Assembly I Y) := w.stack.depth

def sourceTest (o : Arms.Dag.Order I) (S : Finset I) : Assembly I (Mail X I K) :=
  mount (finishScan o S) none ⟨Unit,.endpt,()⟩

def frontStart (c : Machine I X) : Front I X K := .idle c.base id
def rearStart (c : Machine I X) (A : I → I → K) (T : Finset I)
    (μ : List X) : Cursor I X K :=
  .idle c.base ⟨strip (c.baseTable T A),(T \ c.H).image c.ord,0,μ⟩

def unitB (mode : Bool) (A : I → I → K) (S L : Finset I) (c : Machine I X)
    (μ : List X) (p : Ports X) (lower : Assembly I (Mail X I K)) :=
  mount (unpack p c S L) none
    (mount (inspect (block c.H A) (L \ S) c) (frontStart c)
      (mount (followB mode A S L c) (rearStart c A (L \ S) μ) lower))

def machineB (mode : Bool) (A : I → I → K) (S : Finset I) (c : Machine I X)
    (μ : List X) (p : Ports X) (L : Finset I) :
    List (Finset I) → Assembly I (Mail X I K)
  | [] => sourceTest c.row S
  | H::hs => unitB mode A S L (c.slab H) μ p
      (machineB mode A S c μ p (L \ H) hs)

theorem machine_depth (hs : List (Finset I)) :
    (machineB mode A S c μ p L hs).clock = 3 * hs.length + 1 := by
  induction hs generalizing L with
  | nil => rfl
  | cons H hs ih =>
    change (machineB mode A S c μ p (L \ H) hs).clock + 3 = _
    rw [ih,List.length_cons];omega

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
