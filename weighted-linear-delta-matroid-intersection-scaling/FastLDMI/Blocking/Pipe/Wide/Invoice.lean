import FastLDMI.Blocking.Pipe.Wide.Advance
import FastLDMI.Blocking.Pipe.Series.MinorBill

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
structure Invoice (c t : ℕ) (m m' : State d K) (cost columns orders : ℕ) : Prop where
  charged : ∃ check work,
    cost ≤ check + work ∧
    check*meterScale d + Screen.total t d.successes m'.pages ≤
      refreshBudget d t 4 columns +
        Screen.total t d.successes m.pages ∧
    work*d.bulk ≤ 10^26*tariff d c*(orders+d.trail)

theorem funds (a : Covers x d k c t) {work check tally : ℕ}
    (g : work*d.bulk ≤ check*d.bulk + allowance d c tally) :
    (work-check+10000*d.capacity)*d.bulk +
      227000*tariff d c*(0+d.trail) ≤
        10^26*tariff d c*(tally+d.trail) := by
  have u : (work-check)*d.bulk ≤ allowance d c tally := by rw [Nat.sub_mul];omega
  have r := levy a
  have z := Nat.le_mul_of_pos_right (tariff d c) (positive_trail a.balance)
  unfold allowance at u
  rw [add_mul]
  ring_nf at u r z ⊢
  omega

variable (v : Session m₀ c₀ z₀ x bal k c t y₀ out₀)
include v

theorem Session.rejection_charge (H : SetOf d) :
    Invoice c t m₀ (truncate y₀.value z₀.sources H).value
      (y₀.cost+(truncate y₀.value z₀.sources H).cost+1000*d.capacity)
      z₀.ids.length (z₀.volume (current z₀) out₀) := by
  let b := (chosen x bal z₀).cost
  refine ⟨b,y₀.cost-b+10000*d.capacity,?_,?_,(Nat.le_add_right ..).trans (funds v.covers v.certified.charge)⟩
  · have := truncate_time y₀.value z₀.sources H
    have := positive_capacity bal
    omega
  have h := v.certified.activation
  rw [v.arrival.pages] at h
  exact h.trans (Nat.add_le_add_right ((Nat.le_add_right ..).trans
    (Archive.allowance _ _ _ _ (List.toFinset_card_le _))) _)

end
end FastLDMI.Blocking.Tree.Tier.Wide
