import GMP.Daybreak.Machine
import GMP.Epoch.Place

/-!
# Physical placement and restoration of the first page
-/

namespace GMP.Daybreak

open GMP.Cost GMP.Panels GMP.Search GMP.Search.Ordered.Input GMP.Queries
open GMP.Panels.FrozenChart
open GMP.Tour.History (Data)

variable {W : Type}

variable {n m k c cap : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Trail.Library} {U : Plugs.Store}
  {prep : Shelf.ReadWords W} {ask : Shelf.Get W} {w : W}
  {v : Data} {cmd : Kernel.Params}

attribute [local irreducible] FrozenChart.pack FrozenChart.charts

variable {F : Thick.Device W Data} (b : Epoch.Place h F ask c cap) (l : Epoch.Sheet h F)

def full (s : Shelf.Prepared W) (v : Data) : Dawn.Result F :=
  (s,(b.contact,b.cluster,b.cluster,b.cluster,b.markers),(k,cap),
    (Tree.capacity n m,k,l.ledger.time),h.charts.2,h.thinOrigin b.point,b.store,v,l.roll,b.box)

def sides : Tiered.Input :=
  (b.contact,b.cluster,b.cluster,(k,cap),h.thinOrigin b.point,b.store)

def firstInput (v : Data) : Dated.Input F :=
  ((Tree.capacity n m,k,l.ledger.time),b.tools,h.thinOrigin b.point,v,l.roll,b.box)

def firstOutput : Dated.Result F :=
  (l.atlas,(Tree.capacity n m,k,l.ledger.time),b.tools,h.thinOrigin b.point,
    b.today l,l.quick,l.roll)

attribute [local irreducible] Dawn.prepare Dated.prepare Tiered.prepare enroll prepare

theorem assembled {x : Shelf.Office W} {s₀ : Shelf.Prepared W} {pair : Pair}
    (started : (Dawn.prepare prep F x).1 = full b l s₀ v)
    (geo : (Tiered.prepare (sides b)).1 = (pair,b.contact,h.thinOrigin b.point,b.store))
    (same : (enroll h.pack.1.1).1.1 = h.pack.1.1)
    (day : (Dated.prepare F (firstInput b l v)).1 = firstOutput b l) :
    let a := enroll h.pack.1.1
    prepare prep F x = ((s₀,pair,Epoch.pack (b.page l) a.1.2 Epoch.clear),
      (Dawn.prepare prep F x).2 +
        ((Tiered.prepare (sides b)).2 + (a.2 + (Dated.prepare F (firstInput b l v)).2 + 1) + 1)
        + 1) := by
  have t := tables_eq geo F s₀ (Tree.capacity n m,k,l.ledger.time) b.tools (v,l.roll,b.box)
  exact prepare_eq started t same day

theorem registered {u : Epoch.Mutable} (ok : Ready h u) :
    Epoch.Valid h (h.atStart true) (h.atStart true).keep (b.page l)
      (Epoch.pack (b.page l) u Epoch.clear) :=
  ⟨ok.1,ok.2.1,ok.2.2,rfl,rfl⟩

end GMP.Daybreak
