import FastLDMI.Gate.Words

/-! # A fired request carries every input of every search -/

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

theorem fire {s : ServiceSteps.Setup m i K} (α : I → ℤ) (x y : Pkt)
    (l : Listing.ProgramList (mounted s)) (r : accepted (guardedBank s) α x)
    (h : (Console.Link.on (b:=mounted s) (.batch α)).Fire x y l) :
    ∀ w ∈ l, admitted (tableMatch s) (allowed s) w := by
  obtain ⟨u,h,rfl⟩ := h
  have d : (atLabel (mounted s) (.batch α)).body.run x y u :=
    Wires.build_exact.mp (Wires.Direct.exact_device.mp h)
  change (Listing.bind s.ctrl (Listing.Demand.body (session s α) s.data)).run x y u at d
  obtain ⟨k,j,rfl⟩ := d
  exact written s α k (legal_request s r y k j)

theorem clear_rule {b : Book p} {f : Roster.Action m i K} {P : Found → Prop}
    {e : Roster.Matches b f} :
    (∀ u, admitted e P (.outer u)) ∧ (∀ u, admitted e P (.line u)) ∧
    (∀ u, admitted e P (.control u)) := by
  refine ⟨?_,?_,?_⟩ <;> intro _ _ _ v <;> cases v

end
end FastLDMI.Gate
