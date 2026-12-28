import GMP.Press.Send
import GMP.Direct.Service
import GMP.Direct.Scalar
import GMP.Direct.Seed
import GMP.Near.Vista.Inputs
import GMP.Near.Stage.Phase
import GMP.Near.Engine

/-!
# Shared workspace of two opposite orientations

Both orientations inspect the same pivot atlas, row directory and
current forest. The issue register consists of scalar fields and
can be reused for successive probes without changing the snapshot.
-/

namespace GMP.Epoch

open GMP.Search GMP.Search.Ordered.Input UMP.HI
open GMP.Panels GMP.Cost GMP.Reduction.ArrayCode GMP.Outer GMP.Queries
open GMP.Shell.Meta GMP.Panels.FrozenChart

variable {n m k c d j d₀ a₀ : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Trail.Library} {U : Plugs.Store}
  {W V X Y Z : Type} {prep : Shelf.ReadWords W} {ask : Shelf.Get W} {w : W}
  {v : Tour.History.Data} {cmd : Kernel.Params}
  {mode : Shelf.Mode} {D : Dispatch.Service V} {A : Room.Contact W V}

attribute [local irreducible] FrozenChart.pack
open GMP.Direct GMP.Near.Fixed 
open GMP.Hues.Private (Desk)
open GMP.Tour.History (Data)
open GMP.Console (Focus)

variable {F : Thick.Device W Data} {B : h.Bag} {u v₁ : Front (Row n m)}
  {r y i : Row n m} {sel : ℕ} {ban : Classes.Ban}
  {q : Near.Atlas.Store} {P : Tour.Points} {M : Near.Markers.Table}
  {T : h.Itinerary} {ℓ : Tracks.Ledger G} {out : Axis.Tape} {cap : ℕ}
  {f : Bool} {g : Row n m → Bool}

abbrev Nodes := Near.Pivots.Origin × Near.Contact.Base × Cluster.Store
abbrev Index := Near.Registry.Header × Near.Registry.Tools × Plugs.Store
abbrev Current (F : Thick.Device W Data) :=
  Thick.ShelfDay W F.D F.Y × Tour.Quick.State × Press.Roll W
abbrev Payload (F : Thick.Device W Data) := Nodes × Index × Current F
abbrev Part (F : Thick.Device W Data) := Near.Atlas.Rest × Payload F
abbrev Mutable := Desk × Stamp.Store
abbrev Aux (F : Thick.Device W Data) := Mutable × Near.Tier.Request × Part F
abbrev Space (F : Thick.Device W Data) := Near.Replay.State (Aux F)

structure Page (F : Thick.Device W Data) where
  atlas : Near.Atlas.Store
  payload : Payload F

def clear : Near.Tier.Request := ((0,0),(0,(0,0,0),(0,0,0)),0)

def pack (p : Page F) (z : Mutable) (req : Near.Tier.Request) : Space F :=
  (p.atlas.1,z,req,p.atlas.2,p.payload)

structure Valid (h : FrozenChart G s t k a) (u : Front (Row n m)) (g : Row n m → Bool)
    (p : Page F) (e : Space F) : Prop where
  listed : Direct.Listed h u e.2.1.1
  stamp : Stamp.Fits u e.2.1.2
  seen : Stamp.Same g e.2.1.2
  first : e.1 = p.atlas.1
  later : e.2.2.2 = (p.atlas.2,p.payload)

def snap (h : FrozenChart G s t k a) (u : Front (Row n m)) (g : Row n m → Bool)
    (p : Page F) : Near.Bins.Snapshot (Space F) :=
  ⟨Valid h u g p,fun _ => 0,Hues.active u,Hues.color u,numRows n m,Hues.key u⟩

variable {p p' : Page F} {g' : Row n m → Bool} {e : Space F}

theorem changes (ref : u.Refines v₁) :
    Near.Bins.Changes (snap h u g p) (snap h v₁ g' p') :=
  let r := Hues.changes ref
  ⟨r.refs,r.delete,r.merge,r.keep⟩

theorem Valid.mem (ok : Valid h u g p e) : (snap h u g p).valid e := ok

theorem Valid.desc (ok : Valid h u g p e) : e = pack p e.2.1 e.2.2.1 := by
  unfold pack
  exact Prod.ext ok.first (Prod.ext rfl (Prod.ext rfl ok.later))

end GMP.Epoch
