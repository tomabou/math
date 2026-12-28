import GMP.Press.Origin
import GMP.Near.Atlas.Ready

/-!
# A separate copy of the static inputs to the daily atlas

The second copy of the library supplies the row metadata and
ancestry table. The immutable tables inside the office are retained.
-/

namespace GMP.Dawn

open GMP.Cost GMP.Panels GMP.Search GMP.Search.Ordered.Input GMP.Queries
open GMP.Panels.FrozenChart
open GMP.Tour.History (Data)

variable {W : Type}

abbrev Profile :=
  (ℕ × ℕ) × Near.Registry.Header × Array Ancestry.RawAt × Near.Pivots.Origin × Plugs.Store

def outline (x : Shelf.Office W × Press.Kit W) (N : ℕ) : Profile × Shelf.Office W :=
  let src := x.2.1.1
  let k := (Delta.chart x.1).round
  let cap := x.1.2.1.2.1.1.2.1
  let book := src.2.2
  (((k,cap),(N,k,0),book.1.1.2.2.2,(src.1.1,book.2,src.2.1.2),x.2.2),x.1)

def fill (x : Shelf.Office W × Press.Kit W) : Run (Profile × Shelf.Office W) :=
  Cost.bind (Cost.size x.2.1.1.2.1.1) fun N => ret (outline x N)

def profile (prep : Shelf.ReadWords W) (x : Shelf.Office W) : Run (Profile × Shelf.Office W) :=
  Cost.bind (Press.stock prep x) fill

theorem fill_checked : Checked Bit (fill (W := W)) := by
  unfold fill outline Delta.chart
  certify_cost

theorem profile_checked (prep : Shelf.ReadWords W) : Checked Bit (profile prep) :=
  .pipe (Press.stock_checked prep) fill_checked

variable {n m k c cap : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Trail.Library} {U : Plugs.Store}
  {prep : Shelf.ReadWords W} {ask : Shelf.Get W} {w : W}
  {v : Data} {cmd : Kernel.Params}

attribute [local irreducible] FrozenChart.pack FrozenChart.charts

theorem profile_eq {L' : Trail.Library} {w' : W}
    (valid : Trail.Valid h L')
    (st : let x := Delta.opening h L w v U cmd true
          (Press.stock prep x).1 = (x,h.stems L' a.rows v.1.1 w',U))
    (days : cmd.2.1 = cap) :
    let x := Delta.opening h L w v U cmd true
    profile prep x =
      ((((k,cap),(Tree.capacity n m,k,0),h.charts.2,h.thinOrigin v.1.1,U),x),
        (Press.stock prep x).2 + 2 + 1) := by
  have raw : L'.1.2.2.2 = h.charts.2 := congrArg (fun z : Trail.Source => z.2.2.2) valid.source
  simp only [profile,Cost.bind,st,fill,outline,ret,Cost.size,stems,h.chart.size,raw]
  simp only [Delta.chart,Delta.opening,Shelf.resident,FrozenChart.feed,h.round,days]
  rfl

end GMP.Dawn
