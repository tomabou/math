import FastLDMI.Blocking.Pipe.Series.Arrival

/-! The old diagonal and future-row invariant imply all retained entries, including rows just appended. -/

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

namespace Arrival
variable (s : Arrival m₀ c₀ z₀) (g : Ready m₀ bal c₀)
include s g

theorem eligible : z₀.Eligible bal (current z₀) := by
  refine ⟨s.room g,s.paths,s.upper,
    fun i m j q => s.start i m j (sdiff_subset_sdiff s.paths.2.1 Subset.rfl q),?_⟩
  intro j u h i w t
  have y := (s.insertions.backward (s.original g) s.paths j u (mt List.mem_toFinset.mp h)).1
  have p := s.earlier g w
  rw [s.cache,s.insertions.entries _ y _ p]
  rw [s.sources] at y
  split
  next a => exact g.kept _ y _ a t
  next a => exact g.late _ y _ (s.later ((mem_union.mp p).resolve_left a)) t

theorem prepared : c₀.frame.Prepared (frame z₀ (current z₀)) := by
  refine ⟨s.sources,?_,?_⟩
  · change Grows c₀.frame.A z₀.raw c₀.frame.S c₀.frame.L (current z₀)
    rw [← s.sources]
    exact s.insertions.prices (s.original g) s.paths (s.eligible g).guide
  simp only [frame,BandInput.color,s.prior,s.colors,g.active,g.colors,Memo.Frame.rows]

theorem paint : Palette z₀.raw z₀.sources (current z₀) (z₀.color (current z₀)) :=
  ((s.prepared g).valid g.valid).2

theorem converse (j : Index d) (m : j ∈ z₀.avail \ z₀.sources) (p : j ∉ z₀.ids.toFinset) :
    j ∈ c₀.allowed \ c₀.frame.S ∧ Backward c₀.frame.A z₀.raw c₀.frame.L (current z₀) j := by
  obtain ⟨u,v⟩ := s.insertions.backward (s.original g) s.paths j m p
  rw [s.sources] at u
  exact ⟨u,v⟩

end Arrival

end Archive

end
end FastLDMI.Blocking.Tree
