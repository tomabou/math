import FastLDMI.Blocking.Pipe.Series.Round

/-! Termination, the ordered prefix certificate, and a compact bound for the comparison round. -/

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

theorem Admitted.routed (a : Numeric.Rates x C d) (e : 0 < x.base)
    (g : z₀.Admitted x a.shape live) :
    ∃ p, z₀.Routed (z₀.enter x a.shape).value a.shape p ∧
      ∃ out bill, z₀.Trace live p out bill := by
  obtain ⟨p,y,out,vs,bill,r,t,v⟩ :=
    Setup.routed_spec (bids:=z₀.asks) (numericOrder_dense d.capacity) g.guide g.hue
      (capacity a.shape) (g.storage a.shape) (positive_trail a.shape) d.levels false
      (.delayed (hotTile (Mosaic.side_pos a.shape) (g.accurate a)))
  refine ⟨p,?_,out,bill,r,⟨vs,t⟩,?_⟩
  · rw [g.entered a e]
    exact ⟨g.accurate a,y⟩
  simp only [Index,Fintype.card_fin] at v
  exact v

def roots (z : BandInput d V W D K) (live : SetOf d) (out : z.Log live) :=
  (invoices (live \ z.sources) (z.color live) out.paid).card

theorem Trace.gas (h : Curve.Balanced d) (t : z₀.Trace live p out bill) :
    totalGas d.levels d.trail (7*d.levels+3) bill ≤
      25000*Fuel.units d (z₀.roots live out) out.size :=
  Fuel.traffic h (Classical.choose_spec t.timed) t.route

theorem Trace.correct (t : z₀.Trace live p out bill) :
    VerifiedPeriod z₀.raw z₀.sources live (z₀.color live) out := by
  obtain ⟨_,h⟩ := t.timed
  exact h.correct

theorem Trace.prize (h : Curve.Balanced d) (t : z₀.Trace live p out bill)
    (g : z₀.Admitted x h live) (j : Memo.Hit (Ticket D d.capacity) (Index d) K)
    (w : out.winner = some j) :
    RestorePlan.words j.plan ≤ 2*bill.ticks := by
  obtain ⟨_,r⟩ := t.timed
  exact RestorePlan.winner_mass g.guide g.hue (capacity h) (g.storage h) t.route r w

end BandInput

end
end FastLDMI.Blocking.Tree
