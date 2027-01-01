import FastLDMI.Blocking.Pipe.Series.Prior

/-! The actual pivot is a paid transition on the current frame as soon as its Schur-change witness is supplied. -/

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

variable {r₀ : Claim d D} {E₀ : Table d.capacity K}
variable {j₀ : Shift d V W K} {ℓ₀ : Local d K}
namespace Arrival
variable (s : Arrival m₀ c₀ z₀) (g : Ready m₀ bal c₀)
  (a : Budget d x θ C)
  (t : z₀.Certified x a.rates.shape C (current z₀) y₀ out₀)
  (w : WonAt z₀ r₀ P₀)
include s g a t w

variable (f : Fence c₀ z₀ H₀ F₀) (b₀ : j₀.MayFollow z₀ r₀ P₀ H₀)
  (du : Route.Dual z₀.raw z₀.sources P₀ (z₀.raw r₀.left) (z₀.raw r₀.right) E₀)
include f b₀ du

theorem fresh_paid (win : Grant z₀ out₀ r₀ P₀) :
    ∃ n, (frame z₀ (current z₀)).Change out₀
      (j₀.freshFrame z₀ out₀ P₀ (Active.survivors z₀.raw E₀ z₀.sources H₀ P₀ j₀.unused))
        P₀ n := by
  have y := b₀.2 E₀ du
  obtain ⟨h,n,u,p⟩ := win
  have r : Route.Dual z₀.raw z₀.sources P₀ h.request.x h.request.y E₀ := by rw [p];exact du
  exact ⟨n,.update u r
    (y.evolve du f.cut.sub (s.eligible g).guide s.paths w)
    (y.lower du f.cut.sub s.paths w)⟩

theorem fresh_eligible
    (m : Wall.height ℓ₀ d.localRank)
    (q : ∀ i, Live z₀.raw E₀ z₀.sources (current z₀) P₀ i → ∀ j ∈ z₀.avail \ z₀.sources,
      (standard a.rates.shape).block i = (standard a.rates.shape).block j →
        Wall.cell (standard a.rates.shape) ℓ₀ j i = E₀ i ⬝ᵥ z₀.raw j) :
    (j₀.next z₀ y₀.value out₀ P₀ ℓ₀).Eligible a.rates.shape
      (Active.survivors z₀.raw E₀ z₀.sources H₀ P₀ j₀.unused) := by
  have y := b₀.2 E₀ du
  refine ⟨⟨b₀.1,m,Nat.zero_le _,Nat.zero_le _,fun r h => by cases h⟩,y.paths,y.upper,
    y.forward du f.cut.sub (s.eligible g).guide s.paths w,?_⟩
  intro j l _ i u h
  change j ∈ j₀.unused \ (z₀.sources \ P₀) at l
  rw [y.labels] at l
  obtain ⟨p,t⟩ := Active.survived.mp u
  exact (q i (y.lives du f.cut.sub s.paths w i u) j
    (mem_sdiff.mpr ⟨f.cut.sub (mem_sdiff.mp (y.old (mem_sdiff.mp l).1)).1,
      (mem_sdiff.mp l).2⟩) h).trans (y.same i p t j l).symm

end Arrival

end Archive

end
end FastLDMI.Blocking.Tree
