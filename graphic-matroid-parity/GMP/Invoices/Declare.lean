import GMP.Invoices.Combine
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
open GMP.Driver GMP.Graphic GMP.Panels.FrozenChart

def Directions : Prop :=
  ∀ {n m k : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
      {t : State (Node n m) Panels.Bit} {a : Frozen.Archive},
    Budget.Shape n m k → 0 < k → Lower G.matrix s (Driver.dist k) →
    Shelf.Mode.Range .short n (Driver.dist k) → ∀ h : FrozenChart G s t k a,
    Change.Lineage G.matrix s t h.code → Routes.Named a.paths t →
    ∀ L, GMP.Trail.Valid h L → ∀ U, Plugs.Materialized (k,L,h.pack.1.1) U →
    Nonempty (h.Geometry U)

theorem declared {cpu : Machine (Delta.Room W)} {j d₀ a₀ : ℕ} {K : ℝ}
    (read : Shelf.WordLaw prep ask c) (law : Indexed b W)
    (degree : Estimate.Degree cpu j) (key : Estimate.Large cpu b c d₀ a₀ j K)
    (geom : Directions) :
    Shelf.Declared (f:=cpu.engine.sys) .short (cpu.dispatch (Delta.send ask)) (declare prep)
      Tracks.blank ask (Rays.engine W cpu.atRank_checked) (some (cpu.tools (Delta.send ask)))
      c d₀ a₀ j K := by
  intro n m k G s t a sh pos hs range h line named L lib w v U cert stored
  obtain ⟨valid⟩ := geom sh pos hs range h line named L lib U stored
  let F := setup cpu ask c sh pos lib stored valid
  have stage : F.prepared = fun B => Delta.State B false ask c := rfl
  obtain ⟨ℓ,start,zero,first⟩ := opened F law read sh named cert stage rfl
  let flow := F.delta stage
  let d := Estimate.access cpu.fee.entries n m d₀
  refine ⟨F.batch.plan,(F.date start.diary).site,flow.registry start,d,first,
    flow.matches_start start,Nat.le_add_right _ _,flow.probe start v.1.1 w (Nat.le_add_left _ _),
    flow.offers start,?_⟩
  have le := (declare_spec (w:=w) (v:=v) law read sh named stored).2
  exact Estimate.invoice F degree range key sh start zero (declare prep) w v le

theorem short (geom : Directions) : Shelf.Conditional .short := by
  obtain ⟨W,prep,ask,c,read⟩ := Shelf.word_engine
  obtain ⟨cpu⟩ := machine (Delta.Room W)
  obtain ⟨b,law⟩ := indexed W
  obtain ⟨j,degree⟩ := Estimate.degree cpu
  apply Shelf.declaration (D:= cpu.dispatch (Delta.send ask)) (declare:=declare prep)
    (A:=Rays.engine W cpu.atRank_checked) (τ:=some (cpu.tools (Delta.send ask)))
    (f:=cpu.engine.sys) (r:=Tracks.blank) Tracks.badge_scalar read
  intro d₀ a₀
  obtain ⟨K,nn,key⟩ := Estimate.large cpu b c d₀ a₀ j
  exact ⟨j,K,nn,declared read law degree key geom⟩

end GMP.Records
