import FastLDMI.Execution.Console.Transfer
import FastLDMI.Audit.ListingErase.Header

/-! # Service operands independent of the installed code -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Roster
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open Listing (atLabel)
noncomputable section

set_option synthInstance.maxSize 2900
set_option maxRecDepth 4300
set_option maxHeartbeats 370000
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
variable [Field K] [DecidableEq K] {p : Bank m i K} {b : Book p} {d : Global.Label m i}

/-- Data passed to each of the eleven named methods. The outer option
marks the measured setup before an upper-level request. -/
def Operand : Listing.Label i → Type
  | .harvest => Arbor.Store V K
  | .rebuild => Option (Arbor.Store V K × Mat V K)
  | .watch _ => Option (Packet T I K)
  | .batch _ => Option (Listing.Demand.Arg (Packet T I K) RequestT Found Reply)
  | .prepare _ => Listing.Page.Arg Mem PageT
  | .sizes => Numeric.Tree T W × SiteGrid T I W × Finset T
  | .individual | .trial _ => Global.Scene T I K W × (W → Option ℕ)
  | .advance | .low _ => Global.Scene T I K W × (W → ℕ)
  | .high => Global.Scene T I K W × Square T I K × (W → ℕ)

/-- A trace alphabet. No controller, book, solver or fee appears among
the parameters, and field arithmetic is needed only for execution. -/
inductive Word (m i : ℕ) (K : Type) where
  | outer (x : CallTree.Simple)
  | line (x : Boundary.Line m i K)
  | control (x : Steps.Event)
  | service (z : Listing.Label i) (data : Operand (m:=m) (K:=K) z)

end
end FastLDMI.Roster
