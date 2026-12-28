import GMP.Press.Origin
import GMP.Panels.Thick.Near

/-!
# Independent coordinate kit and initial press state

The press protocol also produces labels and threshold records.
The near search needs only the common static data, the path
history and the press roll. Its own lists use a separate registry.
-/

namespace GMP.Dawn

open GMP.Cost GMP.Panels GMP.Search GMP.Search.Ordered.Input GMP.Queries
open GMP.Panels.FrozenChart
open GMP.Tour.History (Data)

variable {W : Type}

abbrev Marked (W : Type) := Shelf.Marked W Tracks.Badge (Press.Desk W)
abbrev Core (F : Thick.Device W Data) :=
  Shelf.Prepared W × Data × Press.Roll W × Thick.Kit W F.D

def kit (prep : Shelf.ReadWords W) (F : Thick.Device W Data) (x : Shelf.Office W) :
    Run (Thick.Kit W F.D × Shelf.Office W) :=
  Cost.bind (Press.stock prep x) fun z =>
    let a := frame F.init.run (z.1,z.2.1,(Delta.chart z.1).round)
    ((a.1.2,a.1.1),a.2)

def retain (F : Thick.Device W Data) (z : Thick.Kit W F.D × Marked W) : Core F :=
  let x := z.2
  (x.1,x.2.2.2.2,x.2.2.2.1.2.1,z.1)

def press (prep : Shelf.ReadWords W) (F : Thick.Device W Data) (x : Shelf.Office W) :
    Run (Core F) :=
  Cost.bind (kit prep F x) fun z =>
    let p := frame (Press.declare prep).run z
    (retain F p.1,p.2)

theorem kit_checked (prep : Shelf.ReadWords W) (F : Thick.Device W Data) :
    Checked Bit (kit prep F) := by
  have mv : Move Bit (fun z : Shelf.Office W × Press.Kit W =>
      (z.1,z.2.1,(Delta.chart z.1).round)) := by
    unfold Delta.chart
    certify_cost
  exact .pipe (Press.stock_checked prep)
    (.output (.input mv (.frame F.init.checked)) .swap)

theorem retain_move (F : Thick.Device W Data) : Move Bit (retain F) := by
  unfold retain
  certify_cost

theorem press_checked (prep : Shelf.ReadWords W) (F : Thick.Device W Data) :
    Checked Bit (press prep F) :=
  .pipe (kit_checked prep F)
    (.output (.frame (Press.declare prep).checked) (retain_move F))

variable {prep : Shelf.ReadWords W} {F : Thick.Device W Data} {x : Shelf.Office W}
  {src : Plugs.Source W} {U : Plugs.Store} {k n m cap : ℕ}
  {box : Thick.Kit W F.D} {K : Press.Kit W} {y : Delta.Room W} {a : Records.Tables}
  {v : Data} {labels : ℕ × Posts.ArrayOf Tracks.Badge}

theorem press_eq
    (st : (Press.stock prep x).1 = (x,src,U)) (round : (Delta.chart x).round = k)
    (setup : (F.init.run (src,k)).1 = box)
    (ready : ((Press.declare prep).run x).1 =
      (x.1,labels,Press.beginAt n m k cap K y a v)) :
    press prep F x = ((x.1,v,Press.blank n k K y,box),
      (Press.stock prep x).2 + (F.init.run (src,k)).2 + 1 +
      ((Press.declare prep).run x).2 + 1) := by
  simp only [press,kit,Cost.bind,frame,st,round,setup,ready]
  rfl

end GMP.Dawn
