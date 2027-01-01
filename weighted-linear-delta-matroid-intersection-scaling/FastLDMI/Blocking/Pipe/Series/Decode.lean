import FastLDMI.Blocking.Pipe.Series.ColumnDelivery

/-! The decoder receives the final palette and the packed representation of still-delayed columns. -/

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

abbrev Victory (d : Curve.Sizes) (D K : Type) :=
  Option (Request D d.capacity K × SetOf d)

def extract (z : BandInput d V W D K) (w : Prepared d D K) (p : SearchResult d D K) :=
  let y := Numeric.pack z.table.pending
  let m := lengthRun z.table.pending
  let r := RestorePlan.action (numericOrder d.capacity) (m.value+1) z.raw w.ordinary p.value.2
  Result.mk r.value (fields 2+2*callWith 1+y.cost+m.cost+arith1+2*fetch1+callWith 5+r.cost+produce 1)

theorem Trace.decode (a : Numeric.Rates x C d) (e : 0 < x.base)
    (g : z₀.Admitted x a.shape live) (t : z₀.Trace live p out bill) :
    RestorePlan.ExactResult z₀.raw z₀.sources live out
      (z₀.extract (z₀.enter x a.shape).value p).value := by
  simp only [extract,g.entered a e,initial,t.bound.answer]
  exact RestorePlan.action_correct _ (RestorePlan.numeric_sorted _) g.guide t.correct

theorem Trace.decode_time (a : Numeric.Rates x C d) (e : 0 < x.base)
    (g : z₀.Admitted x a.shape live) (t : z₀.Trace live p out bill) :
    (z₀.extract (z₀.enter x a.shape).value p).cost ≤
      251000000*Fuel.labor d (z₀.roots live out) out.size := by
  have y := length_time z₀.table.pending
  have z := pack_cost z₀.table.pending
  have w := RestorePlan.action_cost (z₀.table.pending.length+1) (numericOrder d.capacity)
    g.guide t.correct (t.prize a.shape g)
  conv_rhs at w => rw [Axis.length_eq,Fintype.card_fin]
  have m := w.trans (Fuel.restoration a.shape a.exactRanks g.global (Fuel.weight a.shape (t.gas a.shape)))
  have l := g.global.trans (Fuel.global_le a.shape)
  obtain ⟨s,r,_,_,o⟩ := Fuel.labor_facts (roots:=z₀.roots live out) (requests:=out.size) a.shape
  simp only [extract,g.entered a e,initial,t.bound.answer,length_value]
  scalar_charges

end BandInput

end
end FastLDMI.Blocking.Tree
