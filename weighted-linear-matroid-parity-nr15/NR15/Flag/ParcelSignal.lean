import NR15.Flag.ParcelBound
import NR15.Flag.PaleSlipCost

/-! Materialize each bank from two sets of probes. Pair
queries on dark columns use the dark-only evaluation of all
rows. Pair queries on pale columns use the unrestricted
evaluation of the dark rows. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Parcel
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR15.Run Finset Numerical Module
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T : ι → ℝ} {N R : ℕ}



open Sight Echo
variable {δ : ℝ} {u : Bool}

variable {n i j k t b l : ℕ}

abbrev Port (F : Type) := (Site F × Layout) × Params × Echo.Book F
def capacity (p : Params) := if p.2.2 then p.1 else p.2.1
def flip (p : Params) : Params := (p.1,p.2.1,!p.2.2)
def clock (a : Port F) (i : ℕ) :=
  if i < capacity a.2.1 then a.1.2.2.1 i
  else if a.2.1.2.2 then a.1.2.2.2 i else i-a.2.1.2.1
def place (a : Port F) (t : ℕ) : Place F :=
  (a.1.1.1,Sight.slot a.1.1 t)
def pulse (a : Port F) (i j : ℕ) :=
  let w := place a (a.1.2.2.1 j)
  Probe.pairAt w.1.1 (Bottom.depth w) i j
def probe (a : Port F) :=
  rectangle (D (flip a.2.1)) (W (flip a.2.1)) (pulse a)
def call (a : Port F) : Cascade F := ((flip a.2.1,a.1.1,probe a),a.2.2)
def secondary (a : Port F) (j i : ℕ) :=
  let t := clock a j
  let w := place a t
  let Q := a.1.2.1.2 t
  if a.2.1.2.2 then
    if i = Bottom.pivot w then 0 else Pale.Slip.query (w.1,w.2,Q.1) (j-Q.2) i
  else Probe.trialAt w.1.1 (Bottom.depth w) (Bottom.pivot w) i
def raw (a : Port F) :=
  let V := Echo.reply (call a)
  rectangle (D a.2.1) (W a.2.1)
    (fun j i => if j < capacity a.2.1 then V i j else secondary a j i)
def times (a : Port F) :=
  tab 0 (D a.2.1) (fun i => min (size a.1.1) (clock a i))
def output (a : Port F) : Wave.Bank F :=
  (D a.2.1,table a.1.1,times a,raw a)

end NR15.Flag.Ordered.Bottom.Pass.Parcel
