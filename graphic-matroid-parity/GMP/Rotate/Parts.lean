import GMP.Rotate.Next

/-! # The static fields that survive a day boundary -/

namespace GMP.Epoch

open GMP.Search GMP.Search.Ordered.Input UMP.HI
open GMP.Panels GMP.Cost GMP.Reduction.ArrayCode GMP.Outer GMP.Queries
open GMP.Shell.Meta GMP.Panels.FrozenChart GMP.Near.Fixed
open GMP.Direct
open GMP.Hues.Private (Desk)
open GMP.Tour.History (Data)
open GMP.Near.Engine (Batch)
open GMP.Panels.FrozenChart.Printer (resultAt wordAt)

variable {n m k c d j C₁ C₂ C₃ : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {W V X Y : Type} {ask : Shelf.Get W}
  {F : Thick.Device W Data} {B : h.Bag} {u : Front (Row n m)}
  {cap : ℕ} {g : Row n m → Bool} {roll : Press.Roll W} {ids : Array ℕ}
  {p : Page F} {e : Space F}
  {α : Duo (Space F)} {st : α.Active} {x₁ x₂ : Batch 4} {o : Stock α x₁ x₂}
  {b : Place h F ask c cap} {l l' : Sheet h F}
  {Z : Commit.Positions (Row n m)} {Y₀ : (B.view true).Day Z}
  {rate fund : ℕ} {lk : Link b α x₁ x₂ rate}
  {req : Near.Tier.Request} {box : Desk} {x : Direct.Stamp.Store}

attribute [local irreducible] FrozenChart.pack FrozenChart.charts Press.send Tracks.commit
  Dated.prepare

abbrev Terrain := Near.Contact.Base × Cluster.Store
abbrev Extra := Desk × Terrain × Plugs.Store
abbrev Transfer (F : Thick.Device W Data) :=
  Near.Registry.Header × Near.Registry.Tools × Near.Pivots.Origin × Press.Roll W × Thick.Kit W F.D
abbrev Archive (F : Thick.Device W Data) := (Extra × Transfer F) × Stamp.Store

def withdraw (F : Thick.Device W Data) (e : Space F) : Archive F × Data :=
  let z := e.2.2.2.2
  let d := z.2.2
  let w := z.2.1
  ((((e.2.1.1,z.1.2,w.2.2),w.1,w.2.1,z.1.1,d.2.2,d.1.1),e.2.1.2),d.2.1.1)

def restore (F : Thick.Device W Data) (z : (Extra × Stamp.Store) × Dated.Result F) : Space F :=
  let r := z.1.1
  let p := z.2
  (p.1.1,(r.1,z.1.2),clear,p.1.2,(p.2.2.2.1,r.2.1),
    (p.2.1,p.2.2.1,r.2.2),p.2.2.2.2)

theorem withdraw_move (F : Thick.Device W Data) : Move Bit (withdraw F) := by
  unfold withdraw
  certify_cost

theorem restore_move (F : Thick.Device W Data) : Move Bit (restore F) := by
  unfold restore clear
  certify_cost

def insertDay (F : Thick.Device W Data) (x : ((Extra × Transfer F) × Data) × Stamp.Store)
    (t : ℕ) : (Extra × Stamp.Store) × Dated.Input F :=
  let d := x.1.1.2
  ((x.1.1.1,x.2),(d.1.1,d.1.2.1,t),d.2.1,d.2.2.1,x.1.2,d.2.2.2)

theorem insert_move (F : Thick.Device W Data) :
    Move Bit (fun z : (((Extra × Transfer F) × Data) × Stamp.Store) × ℕ => insertDay F z.1 z.2) := by
  unfold insertDay
  certify_cost

end GMP.Epoch
