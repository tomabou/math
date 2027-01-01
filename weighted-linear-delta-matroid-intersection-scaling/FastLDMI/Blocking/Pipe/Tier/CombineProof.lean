import FastLDMI.Blocking.Pipe.Tier.Combine

/-! Entry, preservation and general search charges separate from the diagonal update. -/

namespace FastLDMI.Blocking.Tree.Tier
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

variable {V W D K : Type} [Field K] [DecidableEq K]
    {N m n k b c h j i r q z ℓ C G L M : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
    {θ : MM.Kernels} {u v : Fin N} {S P T R U H : Finset (Fin N)} {φ ψ : Fin N → Fin N}

open Mosaic
open Archive
namespace Combine

variable {m₀ : State d K} {c₀ : Context d K} {z₀ : BandInput d V W D K}
  {bal : Curve.Balanced d} {R₀ : SetOf d}

open BandInput
variable {y₀ : Result (Reply d D K)} {out₀ : z₀.Log (current z₀)}
    {L₀ H₀ P₀ F₀ U₀ : SetOf d}

variable {r₀ : Claim d D} {E₀ : Table d.capacity K}

variable {j₀ : Shift d V W K} {ℓ₀ : Local d K}
variable (s : Arrival m₀ c₀ z₀) (g : Ready m₀ bal c₀)
  (a : Budget d x θ C)
  (t : z₀.Certified x a.rates.shape C (current z₀) y₀ out₀)
  (w : WonAt z₀ r₀ P₀)
include s g a t w

variable (p₀ : Passage j₀ z₀ y₀.value out₀ P₀ F₀ ℓ₀ a.rates.shape x L₀)
include p₀

theorem ready :
    Ready (advance j₀ x a.rates.shape z₀ y₀.value P₀ ℓ₀).value a.rates.shape
      (j₀.later z₀ out₀ P₀ L₀ F₀) ∧
    z₀.volume (current z₀) out₀ + (j₀.later z₀ out₀ P₀ L₀ F₀).frame.reserve ≤
      c₀.frame.reserve + 3*z₀.ids.length + 2*z₀.claims.length := by
  refine ⟨?_,s.balance g a.rates t p₀.paid.choose_spec⟩
  simp only [advance,install_eq _ t,p₀.arrived.entered a.rates a.base]
  have r := p₀.arrived.activation a.rates a.base
  exact ⟨rfl,rfl,p₀.valid,p₀.arrived.reach,.inr ⟨V,W,_,_,_,_,rfl,rfl,r.2.1,
    p₀.arrived.good a.rates,fun j m => ⟨m,fun i h e => ⟨i,h,le_rfl,e⟩⟩⟩,
    p₀.arrived.localDepth,fun j m i h o => p₀.arrived.kept j m (by simp [Shift.next]) i h o,
    p₀.cold⟩

theorem time :
    let z := j₀.next z₀ y₀.value out₀ P₀ ℓ₀
    (advance j₀ x a.rates.shape z₀ y₀.value P₀ ℓ₀).cost ≤
      (z.enter x a.rates.shape).cost + 150*d.capacity := by
  have h := a.permit.positive
  simp only [advance,install_eq _ t]
  simp only [install,subtract_eq]
  scalar_charges


end Combine

end
end FastLDMI.Blocking.Tree.Tier
