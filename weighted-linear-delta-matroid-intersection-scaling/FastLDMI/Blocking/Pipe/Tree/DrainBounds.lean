import FastLDMI.Blocking.Pipe.Tree.CampaignProof

/-! Calibration of the search and refresh bounds against the chosen global profile. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
  {θ : MM.Kernels}
open Group Archive
variable {p quota : ℕ} {g : Index d → Index d} {A B : Sq K d.capacity}
    {S T P H R U : SetOf d} {s : Sheet d.capacity} {f : Forecast d.capacity K}
    {bal : Curve.Balanced d} {c₀ : Archive.Context d K} {m₀ : Archive.State d K}
    {axis : Axis (Index d)} {z₀ z₁ : Physical d.capacity K} {ll rr : List (Group d.capacity K)}
    {r₁ : Authority d.capacity K} {u v i j : Index d}

variable {y y₁ : Chest d K} {z : PacketInput d K} {D₀ : Table d.capacity K}
    {F₀ : SetOf d} {X : Group d.capacity K} {items : List (Record d.capacity K)}

variable {ans : Answer d K} {report : Result (Answer d K)} {move move₁ : Movement d K}
    {parcel : Extract d.capacity K} {m₁ : Archive.State d K} {pkt : Physical.Packet K d.capacity}
    {pay₀ : (packet y s f).Log (current (packet y s f))}

open Mosaic
variable {goal gain count calls time check work vol : ℕ} {c₁ : Archive.Context d K}

def searchFee (d : Curve.Sizes) (x : Curve.Schedule) (C : ℕ) :=
  searches d.capacity * account x C * 500000000000000

theorem periods_bound (a : Curve.Balanced d)
    (v : d.trail*calls ≤ 2*(d.capacity-y.cursor) + credit d.trail y.stack.path +
      2*d.trail*gain) (g : gain ≤ d.successes) :
    d.trail*calls ≤ 5*d.capacity ∧ calls ≤ 5*d.successes ∧ calls ≤ 5*d.capacity := by
  have c := credit_bound y.stack.path d.trail
  have h : d.trail ≤ d.capacity := (Nat.le_mul_of_pos_right _ a.successesPos).trans_eq a.lines
  have r := (Nat.mul_le_mul_left d.trail g).trans_eq a.lines
  have l := positive_trail a
  have t : d.trail*calls ≤ 5*d.capacity := by rw [mul_assoc] at v;omega
  refine ⟨t,?_,(Nat.le_mul_of_pos_left _ l).trans t⟩
  rw [← a.lines,mul_left_comm 5] at t
  exact (Nat.mul_le_mul_left_iff l).mp t

theorem work_bound (a : Numeric.Rates x C d) (z : c₀.frame.reserve = 0)
    (h : d.trail*calls ≤ 5*d.capacity)
    (p : work*d.bulk ≤ costBySlot d x C * allowanceFor c₀ y calls) :
    work ≤ searchFee d x C := by
  have v : allowanceFor c₀ y calls ≤ 10*d.capacity := by
    rw [allowanceFor,z,mul_comm calls];omega
  apply Fuel.tariff_total a
  refine p.trans ((Nat.mul_le_mul_left _ v).trans (le_of_eq ?_))
  unfold costBySlot
  ring

theorem check_bound (a : Numeric.Rates x C d)
    (z : y.diagonal.pages = Archive.blank d)
    (h : calls ≤ 5*d.successes)
    (p : check*meterScale d ≤ refreshBudget d (checkCost x C) (4*calls) (d.capacity-y.cursor) +
      cacheValue x C y) :
    check ≤ refreshPay d x C 20 2 := by
  unfold cacheValue at p
  rw [z] at p
  have t := p.trans (Nat.add_le_add_left (refreshBudget_init a.shape) _)
  refine refresh_total a (show 4*calls ≤ 20*d.successes by omega)
    (show (d.capacity-y.cursor)+d.capacity ≤ 2*d.capacity by omega) (t.trans ?_)
  simp only [refreshBudget,mul_zero,zero_mul,zero_add,mul_add]
  omega

end
end FastLDMI.Blocking.Tree
