import GMP.Rotate.Parts

/-! # One tour commit and one preparation after the last descriptor -/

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

abbrev Record (F : Thick.Device W Data) := ((Extra × Transfer F) × Data) × Stamp.Store

def renew (F : Thick.Device W Data) (z : Record F) :=
  Cost.bind (Cost.add z.1.1.2.1.2.2 1) fun t =>
    let v := frame (Dated.prepare F) (insertDay F z t)
    (restore F v.1,v.2)

theorem renew_checked (F : Thick.Device W Data) : Checked Bit (renew F) := by
  have load := Checked.output (.frame (Dated.prepare_checked F)) (restore_move F)
  have tick : Expr Bit (fun z : Record F => Cost.add z.1.1.2.1.2.2 1) := by certify_cost
  have res := Checked.bind tick (Checked.input (insert_move F) load)
  exact res

def commit (F : Thick.Device W Data) (x : Space F × Array ℕ) :=
  let y := withdraw F x.1
  frame Tracks.commit (y.1,y.2,x.2)

theorem commit_checked (F : Thick.Device W Data) : Checked Bit (commit F) := by
  have mv := Move.comp (.split (withdraw_move F) (.arg (X:=Array ℕ))) .assoc
  have res := Checked.input mv (.frame Tracks.commit_checked)
  exact res

def successor (F : Thick.Device W Data) (x : Space F × Array ℕ) :=
  Cost.bind (commit F x) fun z =>
  Cost.bind (frame Stamp.next ((z.1.1,z.2.2),z.1.2)) (renew F)

theorem successor_checked (F : Thick.Device W Data) : Checked Bit (successor F) := by
  have mv : Move Bit (fun z : Archive F × Array ℕ × Data => ((z.1.1,z.2.2),z.1.2)) := by
    certify_cost
  have step := Checked.pipe (Checked.input mv (.frame Stamp.next_checked)) (renew_checked F)
  exact Checked.pipe (commit_checked F) step

def Sheet.post (l : Sheet h F) (ids : Array ℕ) := Tracks.commit (l.quick.1,ids)

def Place.fresh (b : Place h F ask c cap) (l : Sheet h F)
    (roll : Press.Roll W) (ids : Array ℕ) :=
  Dated.prepare F ((Tree.capacity n m,k,l.ledger.time+1),b.tools,h.thinOrigin b.point,
    (l.post ids).1.2,roll,b.box)

theorem successor_eq (b : Place h F ask c cap) (l : Sheet h F)
    (roll : Press.Roll W) (ids : Array ℕ) (box : Desk) (x : Stamp.Store) (req : Near.Tier.Request) :
    let y := pack ((b.page l).write roll) (box,x) req
    let v := b.fresh l roll ids
    successor F (y,ids) = (restore F (( (box,(b.contact,b.cluster),b.store),(Stamp.next x).1),v.1),
      (l.post ids).2+(2+(1+v.2+1)+1)+1) := rfl

end GMP.Epoch
