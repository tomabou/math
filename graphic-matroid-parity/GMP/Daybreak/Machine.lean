import GMP.Daybreak.First
import GMP.Daybreak.Tables

/-!
# A single preparation for the two numerical engines

The initial request is a fixed empty tuple. The atlas is shared
between the two orientations and the scalar physical probes.
-/

namespace GMP.Daybreak

open GMP.Cost GMP.Panels GMP.Search GMP.Search.Ordered.Input GMP.Queries
open GMP.Panels.FrozenChart
open GMP.Tour.History (Data)

variable {W : Type}

abbrev Result (F : Thick.Device W Data) := Shelf.Prepared W × Pair × Epoch.Space F

def combine (F : Thick.Device W Data) (x : Station W × Epoch.Mutable × Dated.Result F) :
    Result F :=
  let s := x.1
  let p := x.2.2
  let nodes := (p.2.2.2.1,s.2.2.1,s.2.2.2.1)
  let idx := (p.2.1,p.2.2.1,s.2.2.2.2)
  (s.1,s.2.1,p.1.1,x.2.1,Epoch.clear,p.1.2,nodes,idx,p.2.2.2.2)

def launch (F : Thick.Device W Data) (x : Dawn.Result F) : Run (Result F) :=
  Cost.bind (tables F x) fun s =>
    let y := frame (first F) s
    (combine F y.1,y.2)

def prepare (prep : Shelf.ReadWords W) (F : Thick.Device W Data) (x : Shelf.Office W) :
    Run (Result F) :=
  Cost.bind (Dawn.prepare prep F x) (launch F)

theorem combine_move (F : Thick.Device W Data) : Move Bit (combine F) := by
  unfold combine Epoch.clear
  certify_cost

theorem launch_checked (F : Thick.Device W Data) : Checked Bit (launch F) :=
  .pipe (tables_checked F) (.output (.frame (first_checked F)) (combine_move F))

theorem prepare_checked (prep : Shelf.ReadWords W) (F : Thick.Device W Data) :
    Checked Bit (prepare prep F) :=
  .pipe (Dawn.prepare_checked prep F) (launch_checked F)

variable {prep : Shelf.ReadWords W} {F : Thick.Device W Data}
  {x : Shelf.Office W} {d : Dawn.Result F} {t : ℕ}
  {s : Station W} {u : Dated.Input F} {y : Dated.Result F}

theorem prepare_eq
    (started : (Dawn.prepare prep F x).1 = d)
    (geo : tables F d = ((s,u),t))
    (same : (enroll u.2.2.1.2.1).1.1 = u.2.2.1.2.1)
    (dated : (Dated.prepare F u).1 = y) :
    let z := enroll u.2.2.1.2.1
    prepare prep F x = (combine F (s,z.1.2,y),
      (Dawn.prepare prep F x).2 + (t+(z.2+(Dated.prepare F u).2+1)+1) + 1) := by
  simp only [prepare,launch,Cost.bind,frame,started,geo,first_eq F u same,dated]

end GMP.Daybreak
