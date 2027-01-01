import FastLDMI.Blocking.Pipe.Series.ShiftedPage

/-! The proof of the next frame is independent of the dual witness chosen by the concrete implementation. -/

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

theorem passage {j : Shift d V W K} (f : Fence c₀ z₀ H₀ F₀)
    (b : j.MayFollow z₀ r₀ P₀ H₀) (v : Shift.Slow z₀ r₀ P₀ F₀)
    (win : Grant z₀ out₀ r₀ P₀) :
    ∃ R, Passage j z₀ y₀.value out₀ P₀ F₀
      (roll θ a.rates.shape z₀ y₀.value r₀ P₀).value a.rates.shape x R := by
  obtain ⟨m,E,du,q⟩ := s.rolled g a t w
  have y := s.fresh_eligible g a t w f b du m q
  have d := s.fresh_paid g a t w f b du win
  have h := (d.choose_spec.solved (s.valid g a.rates t) t.solved).1
  exact ⟨_,⟨y,s.fresh_cursors g a t w f b du y,h.2⟩,h,d,s.fresh_cold g a t w f b du v⟩

end Arrival

end Archive

end
end FastLDMI.Blocking.Tree
