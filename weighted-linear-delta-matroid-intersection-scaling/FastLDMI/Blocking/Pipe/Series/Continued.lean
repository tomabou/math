import FastLDMI.Blocking.Pipe.Series.MinorBill

/-! A charged successful request renews the frame, pays all requests, and leaves the exact diagonal and screen. -/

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
variable {j₀ : Shift d V W K}
namespace Arrival
variable (s : Arrival m₀ c₀ z₀) (g : Ready m₀ bal c₀)
  (a : Budget d x θ C)
  (t : z₀.Certified x a.rates.shape C (current z₀) y₀ out₀)
  (w : WonAt z₀ r₀ P₀)
include s g a t w

variable (p₀ : Passage j₀ z₀ y₀.value out₀ P₀ F₀
      (roll θ a.rates.shape z₀ y₀.value r₀ P₀).value a.rates.shape x L₀)
include p₀

theorem continued :
    Ready (j₀.continueWith θ x a.rates.shape z₀ y₀.value r₀ P₀).value a.rates.shape
      (j₀.later z₀ out₀ P₀ L₀ F₀) ∧
    z₀.volume (current z₀) out₀ + (j₀.later z₀ out₀ P₀ L₀ F₀).frame.reserve ≤
      c₀.frame.reserve + 3*z₀.ids.length + 2*z₀.claims.length := by
  refine ⟨?_,s.balance g a.rates t p₀.paid.choose_spec⟩
  simp only [Shift.continueWith,Shift.prior_eq _ _ t]
  exact after_entry a.rates a.base p₀.arrived rfl p₀.cold

theorem continued_vault :
    Wall.capital C d.capacity d.globalRank
      (j₀.continueWith θ x a.rates.shape z₀ y₀.value r₀ P₀).value.cache =
    Wall.capital C d.capacity d.globalRank
      (roll θ a.rates.shape z₀ y₀.value r₀ P₀).value := by
  simp only [Shift.continueWith,Shift.prior_eq _ _ t]
  simpa only [saved,Shift.next] using vault_entry a.rates a.base p₀.arrived

theorem continued_time :
    let z := j₀.next z₀ y₀.value out₀ P₀ (roll θ a.rates.shape z₀ y₀.value r₀ P₀).value
    (j₀.continueWith θ x a.rates.shape z₀ y₀.value r₀ P₀).cost ≤
      (roll θ a.rates.shape z₀ y₀.value r₀ P₀).cost + (z.enter x a.rates.shape).cost +
        150*d.capacity := by
  have h := a.permit.positive
  simp only [Shift.continueWith,Shift.prior_eq _ _ t]
  simp only [Shift.prior,subtract_eq]
  scalar_charges

end Arrival

end Archive

end
end FastLDMI.Blocking.Tree
