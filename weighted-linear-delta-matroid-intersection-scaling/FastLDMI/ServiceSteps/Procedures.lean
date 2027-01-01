import FastLDMI.ServiceSteps.Setup

/-! # Named subroutines at the remaining composite calls -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.ServiceSteps
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open Listing (atLabel)
open Audit.MarkedTrace (Run)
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
local notation "DemandT" => Listing.Demand.Arg (Packet T I K) RequestT Found Reply
variable [Field K] [DecidableEq K] {p : Bank m i K} {b : Book p} {d : Global.Label m i}

open Tier.Emit
variable {g : Hardware}

/-- Each constructor names a fixed metered routine together with its
data. The only varying closure data are those of the selected setup. -/
inductive Procedure (m i : ℕ) (K : Type) : Type 1 where
  | prepare : Cache.Rig.Request (Tips m i) (Fin i) K → Procedure m i K
  | solve : Cache.Rig.Exposed (Tips m i) (Fin i) K → Procedure m i K
  | page : (Fin i → ℤ) → Listing.Page.Arg (Archive m i K)
      (Tier.Tail.Progress (Tips m i) (Fin i) K) → Procedure m i K
  | sizes : Roster.Operand (m:=m) (i:=i) (K:=K) .sizes → Procedure m i K
  | single : Roster.Operand (m:=m) (i:=i) (K:=K) .individual → Procedure m i K
  | advance : Roster.Operand (m:=m) (i:=i) (K:=K) .advance → Procedure m i K
  | high : Roster.Operand (m:=m) (i:=i) (K:=K) .high → Procedure m i K

def work (s : Setup m i K) : Procedure m i K → Payment
  | .prepare q => ⟨_,s.rig.prepare q⟩
  | .solve x => ⟨_,s.find x⟩
  | .page α x => Listing.Page.read (Pages.fixed s.bank.cfg s.bank.pricer α) x
  | .sizes y => ⟨_,do
      let B ← Pulse.fst y
      let j ← Pulse.snd y
      let D ← Pulse.fst j
      let l ← Pulse.snd j
      Movement.assess (ordinal m) (Global.both m i) (ordinal _) s.data.M B D l⟩
  | .single y =>
    ⟨_,Pulse.invoke (ClosedCapsule.quote (ordinal m) (Global.both m i) s.hw.kernels.menu y)⟩
  | .advance y =>
    ⟨_,Pulse.invoke (ClosedCapsule.onFin m ⟨0,0,0,0⟩ (Global.both m i) s.seed s.hw.kernels.menu y)⟩
  | .high y =>
    ⟨_,Movement.high (ordinal _) (ordinal m) (Global.both m i) s.seed s.hw.kernels.menu y⟩

end
end FastLDMI.ServiceSteps
