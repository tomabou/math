import FastLDMI.Gate.Exists
import FastLDMI.Execution.Roster.Select

/-! # Transport to the controller with physical parameters -/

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

/-- Predicate on the actual argument of the selected search. -/
def permitted (g : Hardware) (m i N : ℕ) (active : Bool) (s : Finder.Tied.Source K)
    (width : ℕ) : Cache.Rig.Exposed (Term m i) (Fin i) K → Prop :=
  fun x => ready (g.plan m i N active s) (ordinal _) (ordinal _) g.ordinary width x ∧
    Gate.View.safe (g.plan m i N active s) x

def entry (g : Hardware) (v : g.Valid) (h : Geometry m i N u d) (s : Finder.Tied.Source K)
    {b : ℕ} (x : Controls b N m i d.M) : Rack T I K :=
  let r := resize x.slots_ok (g.raw K h x)
  let p := restrict (permitted g m i N x.useTies s x.width) (g.root v m i N x.useTies s x.width)
  let t : Marked.Handler T I K :=
    Summit.handler g.kernels (both m i) d.M x.maxDepth h.size.pos
  clear (Marked.high (strip (Marked.control g.kernels t (r.side p))) d)

def backed (g : Hardware) (v : g.Valid) (h : Geometry m i N u d) (s : Finder.Tied.Source K) :
    Equipment m i K :=
  ⟨staged (stamp g.threshold N m i d.M) (entry g v h s),
    Gliding.Convoy.program g.kernels K m i N u d h,unitMotion g.kernels h⟩

theorem entry_eq (p : Spiral.System) (h : Geometry m i N u d) (s : Finder.Tied.Source K)
    {b : ℕ} (x : Controls b N m i d.M) :
    entry (hardware p) ⟨p,rfl⟩ h s x = clear (dispatch p.plan h s x) := by
  unfold entry Gate.dispatch
  dsimp only
  rw [raw_eq,resize_eq,root_eq,strip_eq,high_eq]
  rfl

theorem backed_eq (p : Spiral.System) (h : Geometry m i N u d) (s : Finder.Tied.Source K) :
    backed (hardware p) ⟨p,rfl⟩ h s = reduced (equipment p.plan p.threshold h s) := by
  have e : entry (hardware p) ⟨p,rfl⟩ h s (b:=p.threshold) =
      fun r => clear (dispatch p.plan h s r) := funext (entry_eq p h s)
  unfold backed
  erw [e]
  rfl

end
end FastLDMI.Gate
