import FastLDMI.Blocking.Pipe.Series.Roll

/-! A rolled diagonal with bounded depth has the exact Schur update on each same-block live entry. -/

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
namespace Arrival
variable (s : Arrival m₀ c₀ z₀) (g : Ready m₀ bal c₀)
  (a : Budget d x θ C)
  (t : z₀.Certified x a.rates.shape C (current z₀) y₀ out₀)
  (w : WonAt z₀ r₀ P₀)
include s g a t w

theorem height : Wall.height y₀.value.cache d.side :=
  fun j => (s.depth g a.rates t j).trans a.allowance.localHeight

theorem rolled :
    Wall.height (roll θ a.rates.shape z₀ y₀.value r₀ P₀).value d.localRank ∧
    ∃ E, Route.Dual z₀.raw z₀.sources P₀ (z₀.raw r₀.left) (z₀.raw r₀.right) E ∧
      ∀ i, Live z₀.raw E z₀.sources (current z₀) P₀ i → ∀ j ∈ z₀.avail \ z₀.sources,
      (standard a.rates.shape).block i = (standard a.rates.shape).block j →
        Wall.cell (standard a.rates.shape) (roll θ a.rates.shape z₀ y₀.value r₀ P₀).value
          j i = E i ⬝ᵥ z₀.raw j := by
  have h := Drive.Input.turn_ok a.permit a.allowance.spare (s.height g a t w)
    w.aux.1 w.aux.2 s.upper w.masked (standard a.rates.shape)
  rw [flags_value] at h
  obtain ⟨h,E,du,v⟩ := h
  exact ⟨h,E,du,fun i r j u p => v i r j p (s.read g a.rates t j u i r.mem p)⟩

end Arrival

end Archive

end
end FastLDMI.Blocking.Tree
