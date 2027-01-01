import FastLDMI.Blocking.Pipe.Series.InitialBill

/-! The ledger of an executed period exposes both the diagonal and its latent uncharged mass. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

variable {V W D K : Type} [Field K] [DecidableEq K]
    {N m n k b c h j i r q z ℓ C G L M : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
    {θ : MM.Kernels} {u v : Fin N} {S P T R U H : Finset (Fin N)} {φ ψ : Fin N → Fin N}

open Mosaic
namespace Archive

variable {m₀ : State d K} {c₀ : Context d K} {z₀ : BandInput d V W D K}
  {bal : Curve.Balanced d} {R₀ : SetOf d}

open BandInput
variable {y₀ : Result (Reply d D K)} {out₀ : z₀.Log (current z₀)}
    {L₀ H₀ P₀ F₀ U₀ : SetOf d}

namespace Arrival
variable (s : Arrival m₀ c₀ z₀) (g : Ready m₀ bal c₀)
  (a : Numeric.Rates x C d)
  (t : z₀.Certified x a.shape C (current z₀) y₀ out₀)
include s g a t

theorem read (j : Index d) (h : j ∈ z₀.avail \ z₀.sources)
    (i : Index d) (b : i ∈ current z₀)
    (p : (standard a.shape).block i = (standard a.shape).block j) :
    Wall.cell (standard a.shape) y₀.value.cache j i = z₀.raw j i := by
  rw [t.cache,((s.room g).fresh_spec a).2.2.2]
  split
  · rfl
  next n => exact (s.eligible g).kept j h n i b p

theorem unlit (j : Index d) (h : j ∈ z₀.avail \ z₀.sources)
    (i : Index d) (b : i ∈ c₀.future) (k : j < i)
    (p : (standard a.shape).block i = (standard a.shape).block j) :
    Wall.cell (standard a.shape) y₀.value.cache j i = 0 := by
  rw [t.cache,((s.room g).fresh_spec a).2.2.2]
  split
  · exact s.upper _ _ k.le
  next n =>
    rw [s.cache]
    exact g.late j (s.converse g j h (mt List.mem_toFinset.mp n)).1 i b p

theorem depth : Wall.height y₀.value.cache d.localRank := by
  rw [t.cache]
  exact ((s.room g).fresh_spec a).2.1

theorem vault :
    Wall.capital C d.capacity d.globalRank y₀.value.cache =
      Wall.capital C d.capacity d.globalRank m₀.cache := by
  rw [t.cache,Wall.capital,((s.room g).fresh_spec a).1,s.cache]
  rfl

theorem valid : (frame z₀ (current z₀)).valid := (s.prepared g).valid g.valid

end Arrival

end Archive

end
end FastLDMI.Blocking.Tree
