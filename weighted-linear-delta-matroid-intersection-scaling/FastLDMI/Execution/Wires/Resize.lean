import FastLDMI.Execution.Wires.Driver

/-! # Straight-line stages of page growth

A state holds the current width, page and counter. Computing the
next width feeds one wire into the expansion and keeps the same
wire for the next round. The guard reads both old and new counters. -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Wires
open Subcalls Scaling Global Numeric Numeric.Machine Numeric.Dynamic Listing
noncomputable section

set_option maxHeartbeats 390000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I S H : Type} {i m n r N u : ℕ}
    {k : X → CallTree.Payment}

namespace Resize
open Margin
abbrev State (B : Type) := ℕ × B × ℕ

variable (w : Pages A B C) (R D : ℕ)

def first : Line (Page.read w) (A × ℕ) (State B) :=
  .seq (.frame [.load,.load] (.both .fst (.seq .snd (.arith firstCode))) [.store,.store,.jump])
    (.frame [] (.both .snd (.call (.start w))) [.store,.store,.store])

def expand : Line (Page.read w) (State B) (State B) :=
  .seq (.frame [.load]
    (.both (.seq .snd .fst) (.seq (.both (.param R) .fst) (.arith stepCode)))
    [.store,.store,.jump])
    (.both .snd (.call (.expand w)))

def guard : Line (Page.read w) (State B × State B) Bool :=
  .frame [.load,.load,.load,.load]
    (.seq (.both (.param R)
      (.both (.seq .fst (.seq .snd .snd)) (.seq .snd (.seq .snd .snd))))
      (.arith (testCode D))) []

def advance : Line (Page.read w) (State B × State B) (State B) :=
  .frame [] .snd [.store,.store,.store,.jump]

def finish : Line (Page.read w) (State B × State B) C :=
  .frame [.load,.load,.load,.store,.store,.store,.jump]
    (.seq (.both (.seq .snd (.seq .snd .fst))
      (.both (.seq .fst .fst) (.seq .fst (.seq .snd .snd))))
      (.call (.commit w))) [.store]

def cycle : Loop (Page.read w) (State B) (State B) C :=
  ⟨expand w R,guard w R D,true,advance w,finish w⟩

def program : Driver (Page.read w) (A × ℕ) C :=
  .loop (first w) (cycle w R D)

end Resize

end
end FastLDMI.Wires
