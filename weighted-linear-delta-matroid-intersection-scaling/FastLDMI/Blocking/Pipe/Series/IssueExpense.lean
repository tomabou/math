import FastLDMI.Blocking.Pipe.Series.Issue

/-! All drivers use their own measured times. Activation retains its separate exact fee for the cursor analysis. -/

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

theorem Trace.billable (a : Numeric.Rates x C d) (e : 0 < x.base)
    (g : z₀.Admitted x a.shape live) (t : z₀.Trace live p out bill) :
    (p.cost+(z₀.extract (z₀.enter x a.shape).value p).cost+100)*d.bulk ≤
      37000000000000*(Fuel.tariff d x C*Fuel.demand d (z₀.roots live out) out.size) := by
  have f := Nat.mul_le_mul_right d.bulk (t.auxiliary a e g)
  rw [mul_assoc] at f
  exact f.trans (Nat.mul_le_mul_left _ (Fuel.priced a e))

theorem issue_time (z : BandInput d V W D K) (x : Curve.Schedule) (bal : Curve.Balanced d)
    (p : SearchResult d D K) :
    (z.issue x bal p).cost ≤ (z.enter x bal).cost+(z.deliveries x p).cost+
      (p.cost+(z.extract (z.enter x bal).value p).cost+100) := by
  simp only [issue];scalar_charges

theorem Trace.expense (a : Numeric.Rates x C d) (e : 0 < x.base)
    (g : z₀.Admitted x a.shape live) (t : z₀.Trace live p out bill) :
    (z₀.issue x a.shape p).cost*d.bulk ≤ (z₀.activate x a.shape).cost*d.bulk+
      fees d x C (z₀.volume live out) := by
  have r := Nat.mul_le_mul_right d.bulk (issue_time z₀ x a.shape p)
  have s := t.rounds a g.toRoom
  have i := g.entry_bill a
  have b := t.billable a e g
  rw [add_mul,add_mul] at r
  refine r.trans ?_
  calc
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add i s) b
    _ ≤ _ := by
      simp only [fees,volume,Fuel.demand]
      ring_nf
      omega

end BandInput

end
end FastLDMI.Blocking.Tree
