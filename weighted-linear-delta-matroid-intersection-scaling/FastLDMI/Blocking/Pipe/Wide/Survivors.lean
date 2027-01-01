import FastLDMI.Blocking.Pipe.Wide.Truncated
import FastLDMI.Blocking.Pipe.Tier.Restricted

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
  {n k c t C : ℕ} {d : Curve.Sizes}
  {θ : MM.Kernels} {z : Slots} {bal : Curve.Balanced d}
open Mosaic Archive BandInput
variable {m₀ : Archive.State d K} {c₀ : Archive.Context d K}
    {z₀ : BandInput d V W D K} {x : Tools} {ω : Swift.Reader}
    {y₀ : Result (Reply d D K)} {out₀ : z₀.Log (current z₀)}
    {L₀ H₀ P₀ F₀ U₀ : SetOf d} {r₀ : Claim d D} {E₀ : Numeric.Table d.capacity K}
    {j₀ : Shift d V W K} {ℓ₀ : Local d K}
variable (v : Session m₀ c₀ z₀ x bal k c t y₀ out₀)
include v

structure Passage (j : Shift d V W K) (z : BandInput d V W D K)
    (y : Reply d D K) (out : z.Log (current z)) (P F : SetOf d) (m : Local d K)
    (h : Curve.Balanced d) (x : Tools) (k : ℕ) (R : SetOf d) : Prop where
  arrived : Wide.Admitted x h (j.next z y out P m) R k
  valid : (j.freshFrame z out P R).valid
  paid : ∃ n, (frame z (current z)).Change out (j.freshFrame z out P R) P n
  cold : Cold m h (j.unused \ (z.sources \ P)) F

variable (w : WonAt z₀ r₀ P₀) (f : Fence c₀ z₀ H₀ F₀) (b : j₀.MayFollow z₀ r₀ P₀ H₀)
  (du : Route.Dual z₀.raw z₀.sources P₀ (z₀.raw r₀.left) (z₀.raw r₀.right) E₀)
include w f b du

theorem Session.fresh_paid (win : Grant z₀ out₀ r₀ P₀) :
    ∃ n, (frame z₀ (current z₀)).Change out₀
      (j₀.freshFrame z₀ out₀ P₀ (Active.survivors z₀.raw E₀ z₀.sources H₀ P₀ j₀.unused))
        P₀ n := by
  have y := b.2 E₀ du
  obtain ⟨h,n,u,p⟩ := win
  have r : Route.Dual z₀.raw z₀.sources P₀ h.request.x h.request.y E₀ := by rw [p];exact du
  exact ⟨n,.update u r
    (y.evolve du f.cut.sub v.feed.guide v.arrival.paths w)
    (y.lower du f.cut.sub v.arrival.paths w)⟩

theorem Session.fresh_cursors
    (q : Feed (j₀.next z₀ y₀.value out₀ P₀ ℓ₀) bal
      (Active.survivors z₀.raw E₀ z₀.sources H₀ P₀ j₀.unused) k) :
    let z := j₀.next z₀ y₀.value out₀ P₀ ℓ₀
    (source x bal z).ReadyFor z.avail z.sources
      (Active.survivors z₀.raw E₀ z₀.sources H₀ P₀ j₀.unused) z.ids.toFinset z.pages := by
  let z := j₀.next z₀ y₀.value out₀ P₀ ℓ₀
  let R := Active.survivors z₀.raw E₀ z₀.sources H₀ P₀ j₀.unused
  have y := b.2 E₀ du
  let u : Screen.Change (source x bal z₀) z₀.avail z₀.sources (current z₀)
      (source x bal z) z.avail z.sources R z.ids.toFinset :=
    ⟨rfl,rfl,fun j m _ => y.backward du f.cut.sub v.feed.guide v.arrival.paths w j m⟩
  exact u.restore v.certified.exactPages (v.feed.good v.covers) (q.good v.covers) (q.price v.covers)


end
end FastLDMI.Blocking.Tree.Tier.Wide
