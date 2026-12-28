import GMP.Startup.Execution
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
open GMP.Shell.Meta

variable {b : ℕ} {ℓ : Tracks.Ledger G}
variable {cpu : Machine (Delta.Room W)} (F : h.Study cpu)

open GMP.Panels.FrozenChart

theorem first_tree (h : FrozenChart G s t k a) :
    h.emptyBag.activeAt = Refresh.onTree s h.roots := by
  simp [Bag.activeAt,Bag.free,h.empty_proposal,h.empty_spent]

noncomputable def setup (cpu : Machine (Delta.Room W)) (ask : Shelf.Get W) (c : ℕ)
    (sh : Budget.Shape n m k) (pos : 0 < k) (lib : Trail.Valid h L)
    (stored : Plugs.Materialized (k,L,h.pack.1.1) U) (geometry : h.Geometry U) :
    h.Study cpu :=
  ⟨fun B => Delta.State B false ask c,pos,sizes sh,L,lib,U,stored,a.rows,h.chart,geometry⟩

theorem opened (law : Indexed b W) (read : Shelf.WordLaw prep ask c)
    (sh : Budget.Shape n m k) (named : Routes.Named a.paths t)
    (cert : Shelf.Certified h ask c w v)
    (stage : F.prepared = fun B => Delta.State B false ask c) (rows : F.rows = a.rows) :
    ∃ ℓ : Tracks.Ledger G, ∃ start : F.Daily h.emptyBag ℓ, ℓ.time = 0 ∧
      Shelf.Opened (declare prep) Tracks.blank (F.date start.diary).site h false
        (Shelf.policy n k) F.library w v F.store := by
  obtain ⟨ℓ,time,tree,snap⟩ := cert.ledger (Tracks.wall (2*k+1))
  obtain ⟨⟨q,state,eq⟩,_⟩ := declare_spec (w := w) (v := v) law read sh named F.stored
  have ready : F.prepared h.emptyBag q := by rw [stage]; exact state
  have now : ℓ.tree ℓ.time = h.emptyBag.activeAt := by rw [time,tree,first_tree]
  have start : F.Daily h.emptyBag ℓ :=
    ⟨Bag.Diary.initial now time,.start,time,⟨q,ready⟩,v,snap⟩
  refine ⟨ℓ,start,time,rfl,Front.Refines.refl _,time,_,_,eq,?_,?_⟩
  · exact logged law _
  refine ⟨(q,Bag.cells h F.store a.rows),#[],v,⟨ready,?_⟩,snap,?_⟩
  · rw [rows]
  change first n m k q (Bag.cells h F.store a.rows) v =
    Tracks.status n m (2*k+1) ℓ.time (q,Bag.cells h F.store a.rows) #[] v
  rw [time]
  rfl

end GMP.Records
