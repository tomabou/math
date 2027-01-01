import FastLDMI.Blocking.Pipe.Series.RoundTrace

/-! Fulfil every fresh-column request recorded by the comparison driver, including unsuccessful trials. -/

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

variable {p : SearchResult d D K} {out : z₀.Log live} {bill : Spool.Bill (Index d)}

def deliveries (z : BandInput d V W D K) (x : Curve.Schedule) (p : SearchResult d D K) :=
  rounds (columnService x d z.table z.lens) p.value.1

theorem Routed.served (a : Numeric.Rates x C d) (g : z₀.Room) {w : Prepared d D K}
    (r : z₀.Routed w a.shape p) :
    ∃ m ms, (z₀.deliveries x p).value = m::ms ∧ stores z₀.raw m p.value.1.cache := by
  obtain ⟨_,y⟩ := r
  exact rounds_head a le_rfl g.global (routed_fresh y) z₀.lens

theorem Trace.delivered (a : Numeric.Rates x C d) (g : z₀.Room)
    (r : z₀.Routed (z₀.enter x a.shape).value a.shape p) (t : z₀.Trace live p out bill) :
    ∃ m ms, (z₀.deliveries x p).value = m::ms ∧ stores z₀.raw m bill.columns := by
  obtain ⟨m,ms,y,u⟩ := r.served a g
  exact ⟨_,_,y,fun i h => u i (t.bound.fetched h)⟩

theorem Room.size (g : z₀.Room) : z₀.asks.length ≤ d.capacity := by
  simpa only [asks,List.length_map] using g.small

theorem Trace.rounds (a : Numeric.Rates x C d) (g : z₀.Room)
    (t : z₀.Trace live p out bill) :
    (z₀.deliveries x p).cost*d.bulk ≤
      64000000000*(Fuel.tariff d x C*Fuel.demand d (z₀.roots live out) out.size) :=
  Fuel.service a (t.gas a.shape)
    (rounds_cost a le_rfl g.global (t.bound.runs.trans (Fuel.search_mono g.size))
      t.bound.volume z₀.lens)

theorem Trace.controller (a : Numeric.Rates x C d) (g : z₀.Room)
    (t : z₀.Trace live p out bill) :
    p.cost ≤ 36000000000000*Fuel.scaled d (z₀.roots live out) out.size :=
  t.bound.time.trans (Fuel.route a.shape (t.gas a.shape) g.size)

end BandInput

end
end FastLDMI.Blocking.Tree
