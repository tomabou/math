import GMP.Dawn.Press
import GMP.Dawn.Profile
import GMP.Terrain.Setup

/-!
# Checked preparation of all immutable data and the day-zero roll
-/

namespace GMP.Dawn

open GMP.Cost GMP.Panels GMP.Search GMP.Search.Ordered.Input GMP.Queries
open GMP.Panels.FrozenChart
open GMP.Tour.History (Data)

variable {W : Type}

abbrev Result (F : Thick.Device W Data) :=
  Shelf.Prepared W × Terrain.Result × (ℕ × ℕ) × Near.Registry.Header ×
  Array Ancestry.RawAt × Near.Pivots.Origin × Plugs.Store ×
  Data × Press.Roll W × Thick.Kit W F.D

def start (prep : Shelf.ReadWords W) (F : Thick.Device W Data) (x : Shelf.Office W) :
    Run (Profile × Core F) :=
  Cost.bind (profile prep x) (frame (press prep F))

def combine (F : Thick.Device W Data) (z : Terrain.Result × Profile × Core F) :
    Result F :=
  let p := z.2.1
  (z.2.2.1,z.1,p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2,z.2.2.2)

def prepare (prep : Shelf.ReadWords W) (F : Thick.Device W Data) (x : Shelf.Office W) :
    Run (Result F) :=
  Cost.bind (Terrain.prepare x) fun s =>
    let y := frame (start prep F) (s.2,s.1)
    (combine F y.1,y.2)

theorem start_checked (prep : Shelf.ReadWords W) (F : Thick.Device W Data) :
    Checked Bit (start prep F) :=
  .pipe (profile_checked prep) (.frame (press_checked prep F))

theorem combine_move (F : Thick.Device W Data) : Move Bit (combine F) := by
  unfold combine
  certify_cost

theorem prepare_checked (prep : Shelf.ReadWords W) (F : Thick.Device W Data) :
    Checked Bit (prepare prep F) :=
  .pipe Terrain.prepare_checked
    (.output (.input .swap (.frame (start_checked prep F))) (combine_move F))

variable {prep : Shelf.ReadWords W} {F : Thick.Device W Data} {x : Shelf.Office W}
  {b : Terrain.Result} {s : Profile} {c : Core F} {p q : ℕ}

theorem prepare_eq
    (geo : (Terrain.prepare x).1 = (x,b))
    (pr : profile prep x = ((s,x),p)) (desk : press prep F x = (c,q)) :
    prepare prep F x = (combine F (b,s,c),(Terrain.prepare x).2 + (p+q+1) + 1) := by
  simp only [prepare,start,Cost.bind,frame,geo,pr,desk]

end GMP.Dawn
