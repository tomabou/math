import FastLDMI.Execution.Wires.Request

/-! # A retry state consists solely of the current search data and two scalar fields

The driver does not carry the Cap positivity proof. The new cap is
computed using one component of the stored header. It never invokes
the header program again for that round. -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Wires
open Subcalls Scaling Global Numeric Numeric.Machine Numeric.Dynamic Listing
noncomputable section

set_option maxHeartbeats 390000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I S H : Type} {i m n r N u : ℕ}
    {k : X → CallTree.Payment}

namespace Retry
open Subcalls.Trial
variable (w : Session A U V X) (d : Data (Fin n) I)

abbrev State (A : Type) := A × ℕ × Bool
abbrev Response (A : Type) := (ℕ × ℕ) × A × ℕ

def first : Line (Demand.read w) A (State A) :=
  .frame [] (.both .keep (.both .one .flag)) [.store,.store]

def bounds : Line (Demand.read w) (State A) (Session.Input A) :=
  .frame [.load,.load,.load,.load] (.both .fst
    (.seq (.both (.param d.M) (.both (.param d.ceiling) .snd)) (.arith Doubling.code)))
    [.store,.store,.store,.store,.jump]

def step : Line (Demand.read w) (State A) (Response A) :=
  .seq (bounds w d) (.both .snd (request w))

def guard : Line (Demand.read w) (State A × Response A) Bool :=
  .frame [.load,.load] (.seq (.seq .snd (.seq .snd .snd)) (.arith Doubling.guardCode)) []

def advance : Line (Demand.read w) (State A × Response A) (State A) :=
  .frame [] (.both (.seq .snd (.seq .snd .fst))
    (.seq (.both (.seq .snd (.seq .snd .snd))
      (.both (.seq .snd (.seq .fst .fst)) (.seq .fst .snd))) (.arith Doubling.changeCode)))
    [.store,.store,.store,.jump]

def finish : Line (Demand.read w) (State A × Response A) A :=
  .frame [] (.seq .snd (.seq .snd .fst)) [.store]

def cycle : Loop (Demand.read w) (State A) (Response A) A :=
  ⟨step w d,guard w,false,advance w,finish w⟩

def program : Driver (Demand.read w) A A := .loop (first w) (cycle w d)

end Retry

end
end FastLDMI.Wires
