import FastLDMI.Gate.Hardware

/-! # The selected bank with proof constraints at the outer root -/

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

variable {g : Hardware}

open Tier.Emit Audit.ListingErase Reduction.Physical

def chosen (v : g.Valid) (K : Type) [Field K] [DecidableEq K] (n x y : ℕ) :
    Bank (rows (labels n x y)) (labels n x y) K :=
  let s := (prepareDims g.degree n x y).out
  let h := Global.shape (labels n x y) (prepareDims_chosen v.positive n x y)
  (g.program v).controller h s
    (backed g v h (Roster.lowerSource v K (size (labels n x y))))

theorem source_chosen (p : Spiral.System) (K : Type) [Field K] [DecidableEq K] (N : ℕ) :
    Roster.lowerSource (g:=hardware p) ⟨p,rfl⟩ K N =
      Spiral.source p.plan.q p.positive (Concrete.verified p K N) :=
  Concrete.source_eq p _

theorem protected_eq (p : Spiral.System) (K : Type) [Field K] [DecidableEq K] (n x y : ℕ) :
    (protectedProgram p).selected K n x y = chosen (g:=hardware p) ⟨p,rfl⟩ K n x y := by
  unfold chosen
  dsimp only
  rw [source_chosen,backed_eq]
  rfl

end
end FastLDMI.Gate
