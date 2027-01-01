import FastLDMI.Audit.MutableLease.Rates

/-! # An event level implementation for the five parallel tables

The projections and tuple-building costs are included. The output values
are assembled from fresh buffers using the very same tabulation loops as
the put and bit instructions proved above. -/

open LDMI
namespace FastLDMI.Audit.MutableLease
open Blocking.Route.Pipe Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Steps Micro
noncomputable section
set_option maxHeartbeats 140000


open Blocking.Route
variable {A B X I K : Type}
def arg (v : A) : Evaluation A := ⟨v,[.load]⟩
def left (q : Evaluation (A × B)) : Evaluation A :=
  q.compose fun z => ⟨z.1,[.load]⟩
def right (q : Evaluation (A × B)) : Evaluation B :=
  q.compose fun z => ⟨z.2,[.load]⟩

variable [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] (w : Zone I X K)

def copy (v : Evaluation (X → A)) (key : Evaluation X) (new : Evaluation A) :=
  (v.paired (key.paired new)).compose (runMicro (putCode K w.dex))

def mark (v : Evaluation (Finset X)) (key : Evaluation X) :=
  (v.paired key).compose (runMicro (setCode K w.dex))

abbrev Shelf (X I K : Type) :=
  Finset X × (X → I → K) × (X → X) × (X → Finset I)

/-- Read the three pairs, their four fields and store the four
references to the new arrays. -/
def pack (q : Shelf X I K) : Evaluation (Memo X I K) :=
  ⟨⟨q.1,q.2.1,q.2.2.1,q.2.2.2⟩,[.load,.load,.load,.load,.load,.load,.load,
    .store,.store,.store,.store]⟩

def shelfWith (zero : Finset I) (b : Memo X I K × X × (I → K)) :=
  let p := arg b
  let m := left p
  let a := left (right p)
  let u := mark w (m.compose fun s => ⟨s.used,[.load]⟩) a
  let x := copy w (m.compose fun s => ⟨s.val,[.load]⟩) a (right (right p))
  let j := copy w (m.compose fun s => ⟨s.key,[.load]⟩) a a
  let z := copy w (m.compose fun s => ⟨s.mask,[.load]⟩) a ⟨zero,[.load]⟩
  (u.paired (x.paired (j.paired z))).compose pack

def shelf := shelfWith w ∅

def writeWith (zero : Finset I) (v : CacheBook I X K) (a : X) (x : I → K) :=
  let q := arg (v,a,x)
  let t := ((left (left q)).paired (right q)).compose (shelfWith w zero)
  let z := copy w (right (left q)) (left (right q)) ⟨none,[.literal]⟩
  t.paired z

def write := writeWith w ∅

end
end FastLDMI.Audit.MutableLease
