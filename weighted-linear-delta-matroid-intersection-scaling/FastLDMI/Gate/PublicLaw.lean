import FastLDMI.Gate.Law
import FastLDMI.ServiceSteps.Chosen

/-! # The public execution uses the matching restricted processor -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Gate
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open Listing (atLabel)
noncomputable section

set_option synthInstance.maxSize 2900
set_option maxRecDepth 4300
set_option maxHeartbeats 650000
set_option linter.unusedSectionVars false

variable {A B C X Y K : Type} {m i n x y N u : ℕ}
local notation "T" => Tips m i
local notation "I" => Fin i
local notation "V" => Axes T I
local notation "W" => Fin m
local notation "Mem" => Archive m i K
local notation "RequestT" => Cache.Rig.Request T I K
local notation "Found" => Cache.Rig.Exposed T I K
local notation "Reply" => Marked.Answer T I
local notation "PageT" => Tier.Tail.Progress T I K
local notation "DemandT" => Listing.Demand.Arg (Packet T I K) RequestT Found Reply
variable [Field K] [DecidableEq K] {p : Bank m i K} {b : Book p} {d : Global.Label m i}

open Tier.Emit
variable {g : Hardware}


local notation "H" => HeapTree (Entry.Code.width m i) m
local notation "Pg" => Raw.Page m i K
local notation "Rq" => Request T W
local notation "Pkt" => Packet T I K

open Audit.ListingErase Reduction.Physical

theorem deployed (v : g.Valid) (K : Type) [Field K] [DecidableEq K] (n x y : ℕ) :
    AdmissibleBook (Book.selected v K n x y) (Gate.chosen v K n x y)
      (Roster.select v K n x y) (allowed (ServiceSteps.install v K n x y)) := by
  have a := install_law (K:=K) v (g.program v)
    (Global.shape (labels n x y) (prepareDims_chosen v.positive n x y))
    (prepareDims g.degree n x y).out
  dsimp only [guardedBank,terminals] at a
  dsimp only [Book.selected, Gate.chosen, Roster.select, ServiceSteps.install]
  exact a

theorem testedBook (a : IntegerAlgorithm) (K : Type) [Field K] [DecidableEq K] (n x y : ℕ) :
    AdmissibleBook (clockBook a K n x y) (Gate.chosen a.property K n x y)
      (Roster.action a K n x y) (allowed (ServiceSteps.install a.property K n x y)) := by
  rw [clockBook_eq]
  exact deployed a.property K n x y

end
end FastLDMI.Gate
