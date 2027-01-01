import FastLDMI.Blocking.Pipe.Series.Period

/-! Conditions at admission involve the old diagonal only on retained positions. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

variable {V W D K : Type} [Field K] [DecidableEq K]
    {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
    {θ : MM.Kernels} {u v : Fin N} {S P T R U H : Finset (Fin N)} {φ ψ : Fin N → Fin N}

namespace BandInput
variable {z₀ : BandInput d V W D K} {live : SetOf d} {bal : Curve.Balanced d}

structure Room (z : BandInput d V W D K) : Prop where
  global : z.table.pending.length ≤ d.globalRank
  localDepth : Wall.height z.cache d.localRank
  small : z.claims.length ≤ d.capacity
  length : z.ids.length ≤ d.capacity
  paired : Ticket.covered z.claims z.ids

structure Eligible (z : BandInput d V W D K) (h : Curve.Balanced d) (live : SetOf d) : Prop
    extends z.Room where
  reach : Mosaic.PathSet z.raw z.avail z.sources live
  upper : Tri z.raw
  sources : ∀ i ∈ z.sources, ∀ j ∈ live \ z.sources, i < j
  kept : ∀ j ∈ z.avail \ z.sources, j ∉ z.ids → ∀ i ∈ live,
    (Mosaic.standard h).block i = (Mosaic.standard h).block j →
    Wall.cell (Mosaic.standard h) z.cache j i = z.raw j i

structure Admitted (z : BandInput d V W D K) (x : Curve.Schedule)
    (h : Curve.Balanced d) (live : SetOf d) : Prop extends z.Eligible h live where
  cursors : (z.screen x h).ReadyFor z.avail z.sources live z.ids.toFinset z.pages
  hue : Palette z.raw z.sources live (z.color live)

theorem Eligible.guide (g : z₀.Eligible bal live) :
    Guide z₀.raw z₀.sources live := by
  refine ⟨g.upper,g.reach.1,g.sources,?_⟩
  intro i e
  exact (g.reach.2.2.1 i (sdiff_subset_sdiff g.reach.2.1 Subset.rfl e)).mp
    (mem_sdiff.mp e).1

theorem Room.fresh_spec (a : Numeric.Rates x C d) (g : z₀.Room) :
    Wall.mass (z₀.fresh x a.shape).value = Wall.mass z₀.cache ∧
    Wall.height (z₀.fresh x a.shape).value d.localRank ∧
    (∀ j ∈ z₀.ids, (z₀.fresh x a.shape).value.base j = z₀.raw j) ∧
    ∀ j i, Wall.cell (Mosaic.standard a.shape) (z₀.fresh x a.shape).value j i =
      if j ∈ z₀.ids then z₀.raw j i else Wall.cell (Mosaic.standard a.shape) z₀.cache j i := by
  obtain ⟨m,t,e,z⟩ := Wall.fresh_spec (z:=d.localRank) a.columns.ticket (positive_capacity a.shape)
    a.shape.positive (Mosaic.standard a.shape) z₀.table z₀.lens z₀.ids z₀.cache g.global
  exact ⟨m,t g.localDepth,e,z⟩

theorem Room.shallow (a : Numeric.Rates x C d) (g : z₀.Room) (i : Index d) :
    ((z₀.data x a.shape).value.terms i).length ≤ d.localRank :=
  Wall.expose_height (g.fresh_spec a).2.1 _ _

end BandInput

end
end FastLDMI.Blocking.Tree
