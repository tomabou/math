import GMP.Dawn.Funded

/-!
# Setup for a near batch

The cost of initialization and the allowance for all writing steps
are bounded simultaneously, with constants uniform over input graphs.
-/

namespace GMP.Dawn

open GMP.Cost GMP.Panels GMP.Search GMP.Search.Ordered.Input GMP.Queries
open GMP.Panels.FrozenChart
open GMP.Tour.History (Data)

variable {W : Type}

variable {prep : Shelf.ReadWords W} {ask : Shelf.Get W} {c r : ℕ}

attribute [local irreducible] FrozenChart.pack FrozenChart.charts
attribute [local irreducible] Terrain.prepare Press.stock Press.declare prepare profile press

theorem prepare_spec (F : Thick.Device W Data)
    (works : Thick.WorksNear F ask c Tour.History.current rankBudget 2)
    (read : Shelf.WordLaw prep ask c) :
    ∃ A r : ℕ,
    ∀ {n m k cap : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
      {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
      {h : FrozenChart G s t k a} {L : Trail.Library} {w : W}
      {v : Data} {U : Plugs.Store} {cmd : Kernel.Params},
    Budget.Shape n m k → Change.Lineage G.matrix s t h.code → Routes.Named a.paths t →
    Trail.Valid h L → Shelf.Certified h ask c w v → Plugs.Materialized (k,L,h.pack.1.1) U →
    cap*(2*k+1)^2 ≤ n → cmd.1 = 2*k+1 → cmd.2.1 = cap →
    let y := prepare prep F (Delta.opening h L w v U cmd true)
    ∃ (u : Near.Contact.Base) (cs : Cluster.Store) (M : Near.Markers.Table) (R : ℕ → Node n m)
      (L' : Trail.Library) (w' : W) (d : F.D) (E₀ : h.Printer) (K : Press.Kit W)
      (fee : ℕ) (T : h.Itinerary) (ℓ : Tracks.Ledger G) (z : Delta.Room W),
      y.1 = (Shelf.static h L w v U,(u,cs,cs,cs,M),(k,cap),(Tree.capacity n m,k,0),
        h.charts.2,h.thinOrigin v.1.1,U,v,Press.blank n k K z,(h.stems L' a.rows v.1.1 w',d)) ∧
      Near.Contact.Context G s a.rows u cs v.1.1 ∧ Boundary.Prepared h R L M ∧
      Thick.Base h L' v.1.1 ∧ h.Extracts ask w' c ∧ F.Known h d ∧
      E₀.Installed K ask fee ∧ fee ≤ r*((2*k+1)*Time.width n) ∧
      E₀.Daybook K true ask c cap h.emptyBag T ℓ ∧ ℓ.time = 0 ∧
      E₀.online K true ask c h.emptyBag T (Press.blank n k K z) ∧
      ℓ.Present (Press.wall k cap true) (Tracks.span n) v ∧
      Press.advance cap k fee ≤ (4*r)*(m*Time.width n) ∧
      y.2 ≤ A*(m*Time.width n) := by
  obtain ⟨r,funds⟩ := Press.funding c
  obtain ⟨A,ok⟩ := prepare_funded F works read funds
  exact ⟨A,r,ok⟩

end GMP.Dawn
