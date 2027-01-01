import FastLDMI.Blocking.Pipe.Series.IssueExpense

/-! One deterministic anticipation period with the adaptive activation proof and the explicit request-serving certificate. -/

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

structure Certified (z : BandInput d V W D K) (x : Curve.Schedule) (h : Curve.Balanced d)
    (C : ℕ) (live : SetOf d) (y : Result (Reply d D K)) (out : z.Log live) : Prop where
  process : Bank.Period (numericOrder d.capacity) z.raw z.sources live (z.color live)
    d.side d.levels (Fuel.store d.capacity) z.asks out
  solved : VerifiedPeriod z.raw z.sources live (z.color live) out
  delivered : ∃ p b, z.Trace live p out b ∧ y = z.issue x h p ∧
    ∃ m ms, (z.deliveries x p).value = m::ms ∧ stores z.raw m b.columns
  choice : RestorePlan.ExactResult z.raw z.sources live out y.value.choice
  colors : y.value.color = out.colors
  reached : y.value.live = live
  cache : y.value.cache = (z.fresh x h).value
  exactPages : (z.screen x h).Exact z.avail z.sources live y.value.pages
  charge : y.cost*d.bulk ≤ (z.activate x h).cost*d.bulk + fees d x C (z.volume live out)
  activation : (z.activate x h).cost*Mosaic.meterScale d +
    Mosaic.Screen.total (checkCost x C) d.successes y.value.pages ≤
    Mosaic.refreshBudget d (checkCost x C) 2 z.ids.toFinset.card +
      Mosaic.Screen.total (checkCost x C) d.successes z.pages

theorem period_spec (a : Numeric.Rates x C d) (e : 0 < x.base)
    (g : z₀.Admitted x a.shape live) :
    ∃ y, z₀.Period x a.shape y ∧ ∃ out, z₀.Certified x a.shape C live y out := by
  obtain ⟨p,r,out,b,t⟩ := g.routed a e
  have v := (g.activation a e).2
  have k := congrArg Prepared.pages (g.entered a e)
  refine ⟨_,⟨p,r,rfl⟩,out,t.route,t.correct,
    ⟨p,b,t,rfl,t.delivered a g.toRoom r⟩,t.decode a e g,?_,?_,?_,?_,t.expense a e g,?_⟩
  · simp only [issue,t.bound.answer,reportEnding]
  · simp only [issue,g.entered a e,initial]
  · simp only [issue,g.entered a e,initial]
  · simp only [issue,k];exact v.1
  simp only [issue,k];exact v.2

end BandInput

end
end FastLDMI.Blocking.Tree
