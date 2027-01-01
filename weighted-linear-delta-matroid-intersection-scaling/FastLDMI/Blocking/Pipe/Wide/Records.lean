import FastLDMI.Blocking.Pipe.Wide.Session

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
open Mosaic Archive BandInput
variable {m₀ : Archive.State d K} {c₀ : Archive.Context d K}
    {z₀ : BandInput d V W D K} {x : Tools} {ω : Swift.Reader}
    {y₀ : Result (Reply d D K)} {out₀ : z₀.Log (current z₀)}
    {L₀ H₀ P₀ F₀ U₀ : SetOf d} {r₀ : Claim d D} {E₀ : Numeric.Table d.capacity K}
    {j₀ : Shift d V W K} {ℓ₀ : Local d K}
variable (v : Session m₀ c₀ z₀ x bal k c t y₀ out₀)
include v

theorem Session.read (j : Index d) (h : j ∈ z₀.avail \ z₀.sources)
    (i : Index d) (b : i ∈ current z₀)
    (p : (standard bal).block i = (standard bal).block j) :
    Wall.cell (standard bal) y₀.value.cache j i = z₀.raw j i := by
  rw [v.certified.cache,(v.feed.refreshed v.covers).2.2]
  split
  · rfl
  next n => exact v.feed.kept j h n i b p

theorem Session.unlit (j : Index d) (h : j ∈ z₀.avail \ z₀.sources)
    (i : Index d) (b : i ∈ c₀.future) (k : j < i)
    (p : (standard bal).block i = (standard bal).block j) :
    Wall.cell (standard bal) y₀.value.cache j i = 0 := by
  rw [v.certified.cache,(v.feed.refreshed v.covers).2.2]
  split
  · exact v.arrival.upper _ _ k.le
  next n =>
    rw [v.arrival.cache]
    exact v.ready.late j (v.arrival.converse v.ready j h (mt List.mem_toFinset.mp n)).1 i b p

theorem Session.zero : Wall.height y₀.value.cache 0 := by
  rw [v.certified.cache]
  exact (v.feed.refreshed v.covers).1

theorem Session.valid : (frame z₀ (current z₀)).valid :=
  (v.arrival.prepared v.ready).valid v.ready.valid

theorem Session.balance {f : Memo.Frame (Index d) K}
    (w : (frame z₀ (current z₀)).Change out₀ f P₀ n) :
    z₀.volume (current z₀) out₀ + f.reserve ≤
      c₀.frame.reserve + 3*z₀.ids.length + 2*z₀.claims.length := by
  have l := w.price v.ready.valid (v.arrival.prepared v.ready) v.certified.solved
  have y := v.arrival.charges v.ready
  have u := v.certified.ordered.2.1
  rw [BandInput.asks,List.length_map] at u
  change z₀.roots (current z₀) out₀ + f.reserve ≤
    c₀.frame.reserve + 2*c₀.frame.added (frame z₀ (current z₀)) + out₀.size at l
  unfold BandInput.volume
  omega

theorem Session.secure {f : Archive.Context d K}
    (h : ∀ j ∈ f.allowed \ f.frame.S, j ∈ z₀.avail \ z₀.sources ∧
      Backward z₀.raw f.frame.A (current z₀) f.frame.L j) :
    Safe f y₀.value.pages :=
  .inr ⟨V,W,source x bal z₀,z₀.avail,z₀.sources,current z₀,rfl,rfl,v.certified.exactPages,
    v.feed.good v.covers,h⟩


end
end FastLDMI.Blocking.Tree.Tier.Wide
