import Rank2.OnlineLocal.StockRefresh
import Rank2.OnlineLocal.StockCopy
import Rank2.OnlineLocal.StockDeliver
import Rank2.OnlineLocal.StockRenew
import Rank2.OnlineLocal.Guard
import Rank2.OnlineLocal.Forest

/-! Interface for executing the square subroutine, and return of
the new shelf, placement, routes and handle. Real control labels
use only finite dictionaries, lists and vectors. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal
open Online UniformForest Local Local.History Forest
variable {m k N d p c b : ℕ}

abbrev SquareResult (m p : ℕ) := Archive m p × Routing m
noncomputable def squareResult (r : SquareResult m p) : Square.Label m p :=
  (r.1.model,r.2.spec)

structure Runner (d m p c b : ℕ) where
  routine : Guard (Square.Routine d m p)
  solve : ∀ u : Archive m p, FF' (Square.run routine.spec u.model) squareResult c b

namespace Stock

structure Response (m k N : ℕ) where
  shelf : Stock m k N
  route : Routing (width k)
  table : Seats m (width k)
  slip : Slip m

noncomputable def Response.spec (v : Response m k N) : Shelf.Result m k :=
  ⟨v.shelf.spec,v.route.spec,v.table.spec,v.slip.spec⟩

def reply (s : Stock m k N) (t : Slip m) (v : Parcel m (width k)) (r : SquareResult (width k) 2)
    (a : Meter.Action) (u : Slip m) (d : ℕ) (h : s.spec.addressable t.spec N) :
    FF' (Flow.send (V:=fun _ : Shelf.Result m k => Shelf.Output k N)
        ⟨Meter.updated s.spec t.spec v.1.spec v.2.view r.1.model a,r.2.spec,v.1.spec,u.spec⟩
        (Shelf.saveCode (Meter.target s.spec t.spec a) d m k N)) (Response.spec (N:=N))
      128 (10*price (N+1)+640) := by
  let t' := s.target t a
  let y := s.update t ⟨v.1,r.1⟩ v.2 a
  let l : Response m k N := ⟨y.val,r.2,v.1,u⟩
  let e := FF'.send (V:=fun _ : Shelf.Result m k => Shelf.Output k N)
    (view:=Response.spec) l (saveCode t'.val d m k N)
  refine ((FF'.charge _ (s.target_cost t a) (FF'.charge _ (s.update_cost t ⟨v.1,r.1⟩ v.2 a)
    e)).pad (b:=10*price (N+1)+640) (by omega)).relabel ?_
  simp only [l,t',y,Response.spec,target_val,update_val _ _ _ _ _ h]

def execute (s : Stock m k N) (t : Slip m) (v : Seats m (width k))
    (e : Runner d (width k) 2 c b) {r : ℕ} (hc : c ≤ r)
    (hw : 2*price (width k)+256 ≤ r) :
    FF' (Flow.after (s.spec.fetch t.spec v.spec d N)
      (Square.run e.routine.spec (s.spec.old t.spec).mem)).retain
      (squareResult (m:=width k) (p:=2)) r (b+5*price (N+1)+304) := by
  let a := ((FF'.after (fetch s t v d hw)
    ((e.solve (s.old t).val.mem).mono hc le_rfl)).retain)
  exact (FF'.charge _ (s.old_cost t) a).pad (by omega)

end Stock
end Rank2.OnlineLocal
