import FastLDMI.Blocking.Pipe.Wide.Issue

namespace FastLDMI.Blocking.Tree.Tier.Wide
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section
set_option synthInstance.maxSize 1800
variable {V W D K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h j i r q ℓ C G L M : ℕ} {d : Curve.Sizes}
  {θ : MM.Kernels} {z : Slots} {bal : Curve.Balanced d}
open BandInput Mosaic
variable {u : BandInput d V W D K} {live : SetOf d} {ω : BandInput.Swift.Reader}
variable {x : Tools} {out : u.Log live} {m₀ : Archive.State d K} {c₀ : Archive.Context d K}

structure Certified (x : Tools) (bal : Curve.Balanced d) (c t : ℕ) (u : BandInput d V W D K)
    (live : SetOf d) (y : Result (Reply d D K)) (out : u.Log live) : Prop where
  ordered : out.ordered = u.asks ∧ out.size + out.unused.length = u.asks.length ∧
    (out.winner = none → out.unused = [])
  solved : VerifiedPeriod u.raw u.sources live (u.color live) out
  delivered : ∃ p, Swift.Report u live p out ∧ y = issue x bal u p ∧
    ∃ A l, (rounds x u p.value).value = A::l ∧ stores u.raw A p.value.request.cache
  choice : RestorePlan.ExactResult u.raw u.sources live out y.value.choice
  colors : y.value.color = out.colors
  reached : y.value.live = live
  cache : y.value.cache = (fresh x bal u).value
  exactPages : (source x bal u).Exact u.avail u.sources live y.value.pages
  charge : y.cost*d.bulk ≤ (chosen x bal u).cost*d.bulk + allowance d c (u.volume live out)
  activation : (chosen x bal u).cost*meterScale d +
    Screen.total t d.successes y.value.pages ≤
      refreshBudget d t 2 u.ids.toFinset.card + Screen.total t d.successes u.pages

theorem period (w : Swift.Available ω) (v : Archive.Arrival m₀ c₀ u)
    (g : Archive.Ready m₀ bal c₀) (a : Covers x d k c t)
    (l : d.capacity*k*d.bulk ≤ c*d.trail)
    (e : u.table.pending.length ≤ k) (b : Wall.height m₀.cache 0) :
    ∃ y, Period ω x bal u y ∧ ∃ out, Certified x bal c t u (Archive.current u) y out := by
  have o := admitted v g a e b
  obtain ⟨p,h,r⟩ := w.complete bal a.sparse (o.ready a)
  rw [o.entered a] at r
  obtain ⟨out,s⟩ := r
  have y := (o.activation a).2
  refine ⟨_,⟨p,h,rfl⟩,out,s.ordered,s.solved,⟨p,s,rfl,received a e s⟩,
    s.choice,s.colors,?_,?_,?_,expense a o.toFeed l s,?_⟩
  all_goals simp only [issue,o.entered a,initial]
  · exact y.1
  exact y.2


end
end FastLDMI.Blocking.Tree.Tier.Wide
