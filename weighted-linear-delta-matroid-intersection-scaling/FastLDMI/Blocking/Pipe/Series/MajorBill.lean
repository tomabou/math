import FastLDMI.Blocking.Pipe.Series.Continued

/-! A successful period is charged for exactly the selected labels and its one diagonal update. -/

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

theorem success_charge :
    Consumption x C m₀ (j₀.continueWith θ x a.rates.shape z₀ y₀.value r₀ P₀).value
      (y₀.cost+(j₀.continueWith θ x a.rates.shape z₀ y₀.value r₀ P₀).cost+1000*d.capacity)
      z₀.ids.length (z₀.volume (current z₀) out₀) 1 P₀.card := by
  let z := j₀.next z₀ y₀.value out₀ P₀ (roll θ a.rates.shape z₀ y₀.value r₀ P₀).value
  let b := (z₀.activate x a.rates.shape).cost
  let c := (z.activate x a.rates.shape).cost
  let k := (z.enter x a.rates.shape).cost
  refine ⟨b+c,y₀.cost-b+10000*d.capacity+(k-c),?_,?_,?_⟩
  · rw [s.continued_vault g a t w p₀,mul_one]
    have q := s.roll_bill g a t w
    have e := s.continued_time g a t w p₀
    dsimp only [k,c,b,z]
    omega
  · have h := t.activation
    rw [s.pages] at h
    have r := p₀.arrived.activation a.rates a.base
    have v := allowance d (checkCost x C) _ _ (List.toFinset_card_le z₀.ids)
    rw [add_mul]
    have l := r.2.2
    simp only [Shift.continueWith,Shift.prior_eq _ _ t,p₀.arrived.entered a.rates a.base,
      BandInput.initial]
    dsimp only [z,b,c]
    change _ + _ ≤ refreshBudget _ _ 2 0 +
      Screen.total (checkCost x C) d.successes y₀.value.pages at l
    omega
  rw [add_mul]
  refine (Nat.add_le_add_left ?_ _).trans (funds a.rates t.charge)
  rw [Nat.sub_mul,Nat.sub_le_iff_le_add,add_comm]
  exact p₀.arrived.entry_bill a.rates

end Arrival

end Archive

end
end FastLDMI.Blocking.Tree
