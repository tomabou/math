import GMP.Panels.Schedule.LocalPlans
import GMP.Panels.Delta.Initial

/-!
# An owned registry passed directly to the batch driver

The near searches use two disjoint mutable indices and a common color
registry. Setup returns the parameters for the scalar reader together
with these three stores. No copy of a mutable array is required.
-/

namespace GMP.Direct

open GMP.Search GMP.Search.Ordered.Input UMP.HI
open GMP.Panels GMP.Cost GMP.Reduction.ArrayCode GMP.Outer GMP.Queries
open GMP.Shell.Meta GMP.Panels.FrozenChart

variable {n m k c d j d₀ a₀ : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Trail.Library} {U : Plugs.Store}
  {W V X Y Z : Type} {prep : Shelf.ReadWords W} {ask : Shelf.Get W} {w : W}
  {v : Tour.History.Data} {cmd : Kernel.Params}
  {mode : Shelf.Mode} {D : Dispatch.Service V} {A : Room.Contact W V}

attribute [local irreducible] FrozenChart.pack

abbrev Setup (W V : Type) := Code (Shelf.Office W) (Shelf.Prepared W × V)

variable {start : Setup W V} {K : ℝ}

def Ready (h : FrozenChart G s t k a) (start : Setup W V)
    (N : h.RegistryPlan true D) (cmd : Kernel.Params)
    (L : Trail.Library) (w : W) (v : Tour.History.Data) (U : Plugs.Store) :=
  let y := start.run (Delta.opening h L w v U cmd true)
  y.1.1 = Shelf.static h L w v U ∧
    (N.catalog h.emptyBag N.start).valid (h.atStart true) y.1.2

noncomputable def charge (h : FrozenChart G s t k a) (start : Setup W V)
    (N : h.RegistryPlan true D) (cmd : Kernel.Params)
    (L : Trail.Library) (w : W) (v : Tour.History.Data) (U : Plugs.Store) :=
  let y := start.run (Delta.opening h L w v U cmd true)
  y.2 + (N.catalog h.emptyBag N.start).credit (h.atStart true) y.1.2

def Supplied (mode : Shelf.Mode) (D : Dispatch.Service V)
    (start : Setup W V) (ask : Shelf.Get W) (A : Room.Contact W V)
    (c d₀ a₀ j : ℕ) (K : ℝ) : Prop :=
  ∀ {n m k : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
      {t : State (Node n m) Bit} {a : Frozen.Archive},
    Budget.Shape n m k → 0 < k → Lower G.matrix s (Driver.dist k) →
    mode.Range n (Driver.dist k) → ∀ h : FrozenChart G s t k a,
    Change.Lineage G.matrix s t h.code → Routes.Named a.paths t →
    ∀ L, GMP.Trail.Valid h L →
    ∀ w v U, Shelf.Certified h ask c w v → Plugs.Materialized (k,L,h.pack.1.1) U →
    ∃ (N : h.RegistryPlan true D) (d : ℕ),
      Ready h start N (Shelf.policy n k) L w v U ∧
      d₀ * batchWidth n m ≤ d ∧
      N.ProbeLaw A (h.stems L a.rows v.1.1 w) U d ∧
      (∀ B i, N.valid B i → B.Bounded true →
        Dispatch.Supports D (B.view true).virtual (N.catalog B i)) ∧
      Shelf.Invoice n m k j K (charge h start N (Shelf.policy n k) L w v U)
        (3*d+a₀+14) N.movePrice N.tariff (N.catalog h.emptyBag N.start).price

end GMP.Direct
