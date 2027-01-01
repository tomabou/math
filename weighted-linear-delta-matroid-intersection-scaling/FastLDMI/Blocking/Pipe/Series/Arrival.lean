import FastLDMI.Blocking.Pipe.Series.Archive

/-! The next period may change the table outside the old live subproblem and append the anticipated positions. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

variable {V W D K : Type} [Field K] [DecidableEq K]
    {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
    {θ : MM.Kernels} {u v : Fin N} {S P T R U H : Finset (Fin N)} {φ ψ : Fin N → Fin N}

open Mosaic
namespace Archive

variable {m₀ : State d K} {c₀ : Context d K} {z₀ : BandInput d V W D K}
  {bal : Curve.Balanced d} {R₀ : SetOf d}

structure Arrival (m : State d K) (c : Context d K) (z : BandInput d V W D K) : Prop where
  cache : z.cache = m.cache
  pages : z.pages = m.pages
  prior : z.prior = m.active
  colors : z.palette = m.colors
  sources : z.sources = c.frame.S
  global : z.table.pending.length ≤ d.globalRank
  small : z.claims.length ≤ d.capacity
  length : z.ids.length ≤ d.capacity
  issued : Ticket.covered z.claims z.ids
  upper : Tri z.raw
  start : ∀ i ∈ z.sources, ∀ j ∈ z.avail \ z.sources, i < j
  available : z.sources ⊆ z.avail
  later : z.ids.toFinset ⊆ c.future
  insertions : Active.Insertions c.frame.A z.raw z.sources c.allowed c.frame.L
    z.avail z.ids.toFinset

def current (z : BandInput d V W D K) := Active.reachable z.raw z.avail z.sources

def frame (z : BandInput d V W D K) (R : SetOf d) : Memo.Frame (Index d) K :=
  ⟨z.raw,z.sources,R,z.color R⟩

namespace Arrival
variable (s : Arrival m₀ c₀ z₀)
include s

theorem paths : PathSet z₀.raw z₀.avail z₀.sources (current z₀) :=
  Active.paths s.upper s.available

variable (g : Ready m₀ bal c₀)
include g

theorem room : z₀.Room :=
  ⟨s.global,s.cache.symm ▸ g.depth,s.small,s.length,s.issued⟩

theorem original : PathSet c₀.frame.A c₀.allowed z₀.sources c₀.frame.L := by
  rw [s.sources]
  exact g.reachable

theorem earlier : current z₀ ⊆ c₀.frame.L ∪ z₀.ids.toFinset :=
  s.insertions.among (s.original g) s.paths

theorem before : c₀.frame.L ⊆ current z₀ :=
  s.insertions.preserved (s.original g) s.paths

theorem charges : c₀.frame.added (frame z₀ (current z₀)) ≤ z₀.ids.length := by
  refine (card_le_card (t:=z₀.ids.toFinset) ?_).trans (List.toFinset_card_le _)
  intro i h
  obtain ⟨u,v⟩ := mem_sdiff.mp h
  obtain ⟨m,p⟩ := mem_sdiff.mp u
  apply (mem_union.mp (s.earlier g m)).resolve_left
  intro d
  apply v
  change i ∉ z₀.sources at p
  exact mem_sdiff.mpr ⟨d,fun t => p (s.sources.symm ▸ t)⟩

end Arrival

end Archive

end
end FastLDMI.Blocking.Tree
