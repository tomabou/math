import FastLDMI.Blocking.Pipe.Series.Admitted

/-! Admissibility suffices for both adaptive activation and ordinary comparison reads. -/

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

theorem Eligible.good (a : Numeric.Rates x C d) (g : z₀.Eligible a.shape live) :
    (z₀.screen x a.shape).Good z₀.avail z₀.sources live := by
  refine ⟨g.reach,?_⟩
  intro j e i u v
  refine (Wall.expose_cell (Mosaic.standard a.shape) (z₀.fresh x a.shape).value j i).trans ?_
  rw [(g.fresh_spec a).2.2.2]
  split
  · rfl
  next y => exact g.kept j e y i u v

theorem Eligible.accurate (a : Numeric.Rates x C d) (g : z₀.Eligible a.shape live) :
    Scalar.accurate z₀.raw (live \ z₀.sources) d.side d.localRank (z₀.data x a.shape).value := by
  refine ⟨fun i _ => g.shallow a i,?_⟩
  intro j t i u v
  apply (g.good a).diagonal j (sdiff_subset_sdiff g.reach.2.1 Subset.rfl t)
    i (mem_sdiff.mp u).1
  apply Fin.ext
  exact ((Mosaic.standard a.shape).band i).symm.trans
    (v.trans ((Mosaic.standard a.shape).band j))

theorem Admitted.activation (a : Numeric.Rates x C d) (p : 0 < x.base)
    (g : z₀.Admitted x a.shape live) :
    let r := z₀.activate x a.shape
    let t := checkCost x C
    r.value.live = live ∧
    (z₀.screen x a.shape).Exact z₀.avail z₀.sources live r.value.page ∧
    r.cost*Mosaic.meterScale d + Mosaic.Screen.total t d.successes r.value.page ≤
      Mosaic.refreshBudget d t 2 z₀.ids.toFinset.card +
        Mosaic.Screen.total t d.successes z₀.pages := by
  simp only [activate,writeSet_value]
  exact Mosaic.checkLive_spec a p g.global (g.shallow a) g.cursors (g.good a)

theorem Admitted.entered (a : Numeric.Rates x C d) (p : 0 < x.base)
    (g : z₀.Admitted x a.shape live) :
    (z₀.enter x a.shape).value = z₀.initial x a.shape live := by
  have r := (g.activation a p).1
  have v := Ticket.offer_value z₀.raw _ z₀.claims z₀.ids g.paired
    (g.fresh_spec a).2.2.1
  simp only [activate,data] at r
  simp only [enter,r,subtract_eq,palette_value,v,initial,activate,data,color,asks]

end BandInput

end
end FastLDMI.Blocking.Tree
