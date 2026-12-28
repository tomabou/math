import GMP.Vault.Refresh
import GMP.Press.Origin

/-! # Joining the empty history to its first coordinate table -/

namespace GMP.Vault

open GMP.Cost GMP.Panels GMP.Queries GMP.Reduction.ArrayCode
open GMP.Near.Fixed GMP.Structures
open GMP.Tour.History (Data)
open GMP.Panels.Thick (Today Four Query)
open GMP.Panels.Dispatch (Request Keys)

variable {E Y W X Z A : Type} {n m k i j t b d c : ℕ}
  {G : Instance (Fin n) (Fin m)} {x : X} {z : Z}
  {unit : Thick.Device W Data}


variable {F : Thick.Device W Data} {ask : Shelf.Get W} {u : Records.Desk (Machine F)}
variable {roll : Press.Roll W} {box : Thick.Kit W F.D} {data : Data}
  {files : ShelfOf F.Y} {next : F.Y} {ids : Array ℕ} {T : Records.Tables}
  {arg : Dispatch.Advance} {cap : ℕ}
variable {prep : Shelf.ReadWords W}
abbrev OfficeIn (W : Type) := Shelf.Marked W Tracks.Badge (Press.Desk W)
abbrev OfficeOut (F : Thick.Device W Data) := Shelf.Marked W Tracks.Badge (Desk F)

def install (F : Thick.Device W Data) (x : Thick.Kit W F.D × OfficeIn W) :
    Run (OfficeOut F) :=
  let v := x.2.2.2
  Cost.bind (frame (refresh F)
    ((x.2.1,x.2.2.1,v.1,v.2.1.1,v.2.1.2.2),0,v.2.2,v.2.1.2.1,x.1)) fun p =>
    let y := frame single ((p.1,p.2.1),p.2.2)
    let t := y.1.1.1
    let w := y.1.1.2
    ((t.1,t.2.1,t.2.2.1,(t.2.2.2.1,(w.2.1,w.2.2,y.1.2),t.2.2.2.2),w.1),y.2)

theorem install_checked (total : Thick.Total F F.cost) : Checked Bit (install F) := by
  unfold install
  certify_cost [refresh_checked F,single_checked total.dates]

def begin (prep : Shelf.ReadWords W) (F : Thick.Device W Data) (x : Shelf.Office W) :
    Run (OfficeOut F) :=
  Cost.bind (Press.stock prep x) fun z =>
  Cost.bind (frame F.init.run (z.1,z.2.1,(Delta.chart z.1).round)) fun a =>
  Cost.bind (frame (Press.declare prep).run (a.2,a.1)) (install F)

theorem begin_checked (prep : Shelf.ReadWords W) (total : Thick.Total F F.cost) :
    Checked Bit (begin prep F) := by
  have mv : Move Bit (fun z : Shelf.Office W × Press.Kit W =>
      (z.1,z.2.1,(Delta.chart z.1).round)) := by
    unfold Delta.chart
    certify_cost
  exact Checked.pipe (Press.stock_checked prep)
    (.pipe (.input mv (.frame F.init.checked))
      (.pipe (.input .swap (.frame (Press.declare prep).checked)) (install_checked total)))

def declare (prep : Shelf.ReadWords W) (total : Thick.Total F F.cost) :
    Shelf.Declare W Tracks.Badge (Desk F) :=
  ⟨begin prep F,begin_checked prep total⟩

end GMP.Vault
