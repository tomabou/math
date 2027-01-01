import FastLDMI.Movement.Compatible
import FastLDMI.ClosedPricing.Controller
import FastLDMI.ClosedCapsule.Finite

/-! # The concrete service table with the refined motion procedures -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Movement
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open Listing (atLabel)
open Roster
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

open Tier.Emit
variable {g : Hardware}

def table (v : g.Valid) (P : Program) (h : Geometry m i N u d)
    (cfg : Margin.Settings) (src : Finder.Tied.Source K) : Roster.Action m i K :=
  let base := ClosedPricing.build P.matrices P.degree h cfg (g.equipment v h src)
  let header := stamp g.threshold N m i d.M
  let x := header.val
  let r := resize x.slots_ok (g.raw K h x)
  let find := Platter.Concrete.search (g.plan m i N x.useTies src)
    (ordinal _) (ordinal _) v.functional x.width
  let t : Marked.Handler (Term m i) (Fin i) K :=
    Summit.handler g.kernels (both m i) d.M x.maxDepth h.size.pos
  let c := Global.Concrete.strip (Marked.control g.kernels t (r.side (Platter.procedure find)))
  let w := ordinal m
  let k := ordinal i
  let a := ordinal (Numeric.Entry.Code.width m i)
  let e := Global.both m i
  let seed := Global.terminal h.vertex_pos i
  fun z => match z with
  | .harvest => fun y => ⟨_,Harvest.Code.run base.cfg.both base.cfg.right m y⟩
  | .rebuild => Listing.dispatch header (fun y => ⟨_,Marked.boot c y⟩)
  | .watch α => Listing.dispatch header (fun y => ⟨_,Marked.watchProgram c α y⟩)
  | .batch α => Listing.dispatch header (Listing.Demand.read (Upper.search c r find α))
  | .prepare α => Listing.Page.read (Pages.fixed base.cfg base.pricer α)
  | .sizes => fun y => ⟨_,do
      let B ← Pulse.fst y
      let j ← Pulse.snd y
      let D ← Pulse.fst j
      let l ← Pulse.snd j
      assess w e a d.M B D l⟩
  | .individual => fun y => ⟨_,Pulse.invoke (ClosedCapsule.quote w e g.kernels.menu y)⟩
  | .trial _ => fun y => ⟨_,Pulse.invoke (quoteAll w k a e g.kernels.menu y).result⟩
  | .advance => fun y => ⟨_,Pulse.invoke (ClosedCapsule.onFin m ⟨0,0,0,0⟩ e seed g.kernels.menu y)⟩
  | .high => fun y => ⟨_,high a w e seed g.kernels.menu y⟩
  | .low _ => fun y => ⟨_,Pulse.invoke (raiseAll w a e seed g.kernels.menu y).result⟩

end
end FastLDMI.Movement
