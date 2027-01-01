import FastLDMI.Blocking.Pipe.Series.Consumption

/-! The cost of a rejection period includes an allowance for call overhead and the explicit prefix trimming. -/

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

namespace Arrival
variable (s : Arrival m₀ c₀ z₀) (g : Ready m₀ bal c₀)
  (a : Numeric.Rates x C d)
  (t : z₀.Certified x a.shape C (current z₀) y₀ out₀)
include s g a t

theorem rejection_charge (H : SetOf d) :
    Consumption x C m₀ (truncate y₀.value z₀.sources H).value
      (y₀.cost+(truncate y₀.value z₀.sources H).cost+1000*d.capacity)
      z₀.ids.length (z₀.volume (current z₀) out₀) 0 0 := by
  let b := (z₀.activate x a.shape).cost
  refine ⟨b,y₀.cost-b+10000*d.capacity,?_,?_,(Nat.le_add_right ..).trans (funds a t.charge)⟩
  · change y₀.cost+_+_+Wall.capital C d.capacity d.globalRank y₀.value.cache ≤ _
    rw [s.vault g a t]
    have := truncate_time y₀.value z₀.sources H
    have := positive_capacity a.shape
    omega
  have h := t.activation
  rw [s.pages] at h
  exact h.trans (Nat.add_le_add_right ((Nat.le_add_right ..).trans
    (allowance _ _ _ _ (List.toFinset_card_le _))) _)

end Arrival

end Archive

end
end FastLDMI.Blocking.Tree
