import FastLDMI.Blocking.Pipe.Wide.Invoice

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
variable (p₀ : Passage j₀ z₀ y₀.value out₀ P₀ F₀ ℓ₀ bal x k L₀)
include p₀

theorem Session.success_charge :
    Invoice c t m₀ (advance j₀ x bal z₀ y₀.value P₀ ℓ₀).value
      (y₀.cost+(advance j₀ x bal z₀ y₀.value P₀ ℓ₀).cost+1000*d.capacity)
      z₀.ids.length (z₀.volume (current z₀) out₀) := by
  let z := j₀.next z₀ y₀.value out₀ P₀ ℓ₀
  let b := (chosen x bal z₀).cost
  let c := (chosen x bal z).cost
  let k := (enter x bal z).cost
  refine ⟨b+c,y₀.cost-b+10000*d.capacity+(k-c),?_,?_,?_⟩
  · have e := v.advance_time p₀
    dsimp only [k,c,b,z]
    omega
  · have h := v.certified.activation
    rw [v.arrival.pages] at h
    have r := p₀.arrived.activation v.covers
    have vv := Archive.allowance d t _ _ (List.toFinset_card_le z₀.ids)
    rw [add_mul]
    have l := r.2.2
    simp only [advance,v.install_eq,p₀.arrived.entered v.covers,
      initial]
    dsimp only [z,b,c]
    change _ + _ ≤ refreshBudget _ _ 2 0 +
      Screen.total t d.successes y₀.value.pages at l
    omega
  rw [add_mul]
  refine (Nat.add_le_add_left ?_ _).trans (funds v.covers v.certified.charge)
  rw [Nat.sub_mul,Nat.sub_le_iff_le_add,add_comm]
  exact p₀.arrived.cost v.covers

end
end FastLDMI.Blocking.Tree.Tier.Wide
