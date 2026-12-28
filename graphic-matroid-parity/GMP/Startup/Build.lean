import GMP.Startup.Read
namespace GMP.Records

open GMP.Cost GMP.Search GMP.Search.Ordered.Input GMP.Panels UMP.HI
open GMP.Reduction.ArrayCode GMP.Outer GMP.Queries
open GMP.Near.Fixed

variable {n m k c d : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Trail.Library} {U : Plugs.Store}
  {W : Type} {prep : Shelf.ReadWords W} {ask : Shelf.Get W} {w : W}
  {v : Tour.History.Data} {cmd : Kernel.Params}

attribute [local irreducible] FrozenChart.pack

abbrev Parcels := Bounds.Header × Posts.ArrayOf Tracks.Badge × Plugs.Record
abbrev Device (W : Type) := Desk (Delta.Room W)

def parcels (x : Shelf.Office W) : Run Parcels := Kernel.two boot lists x

def restored (x : Parcels × Shelf.Office W × Delta.Room W) (stride : ℕ) (ids : Array ℕ) :
    Shelf.Marked W Tracks.Badge (Device W) :=
  let hdr := x.1.1
  let z := x.2.1
  let n := z.1.2.1.1.1.1
  let rows := z.2.1.2.2.2.rows
  let D := z.2.2
  let table : Tables := (rows,n,stride,x.1.2.2)
  (z.1,(hdr.1.2,x.1.2.1),(hdr.2,0),(ids,x.2.2,table),D)

def assemble (x : Parcels × Shelf.Office W × Delta.Room W) :=
  Cost.bind (Cost.mul 2 x.1.1.1.2) fun stride =>
  Cost.bind (Cost.extend (x,stride) 0 (0 : ℕ)) fun u =>
  ret (restored u.1.1 u.1.2 u.2)

theorem assemble_checked : Checked Bit (assemble (W := W)) := by
  unfold assemble restored
  certify_cost

def register (prep : Shelf.ReadWords W) (x : Shelf.Office W) :=
  Cost.bind (keep x (parcels x)) fun u =>
  Cost.bind (Cost.frame (Delta.initial prep).run (u.2,u.1)) assemble

def declare (prep : Shelf.ReadWords W) : Shelf.Declare W Tracks.Badge (Device W) :=
  ⟨register prep,Checked.pipe (Kernel.two_checked boot_checked lists_checked)
    (.pipe (.input Move.swap (.frame (Delta.initial prep).checked)) assemble_checked)⟩

end GMP.Records
