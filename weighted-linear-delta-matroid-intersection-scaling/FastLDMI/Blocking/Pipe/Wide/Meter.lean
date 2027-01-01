import FastLDMI.Blocking.Pipe.Wide.ScreenRate

namespace FastLDMI.Blocking.Tree.Tier.Wide
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section
set_option synthInstance.maxSize 1800

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h q z ℓ C G L M a : ℕ} {x : Tools} {ω : BandInput.Swift.Reader} {τ w : ℕ} {d : Curve.Sizes}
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
    {pay₀ : (packet y s f).Log (Archive.current (packet y s f))}

open Mosaic
variable {δ : Latch (Index d)} {V : SetOf d} {table table₀ : Local d K} {c₁ : Archive.Context d K}
variable {α : Epoch.Source d K} {Q Q₁ Q₂ : SetOf d} {r : ℕ} {z₂ : Physical d.capacity K}
  {B₁ B₂ : Sq K d.capacity} {edge : Slots} {D₁ D₂ : Movement d K}
variable {gain fee count calls time check work vol : ℕ}
def refreshPay (d : Curve.Sizes) (t p q : ℕ) :=
  p*(9200000*(checkCalls d*t)*(Nat.log 2 (d.side+1)+1)) + q*(50000000*(checkCalls d*t))

theorem refresh_total {a b periods entries : ℕ}
    (h : Covers x d w c t) (p : periods ≤ a*d.successes) (q : entries ≤ b*d.capacity)
    (e : check*meterScale d ≤ refreshBudget d t periods entries) :
    check ≤ refreshPay d t a b := by
  apply (Nat.mul_le_mul_right_iff (meter_pos h.balance)).mp
  refine le_trans e (Nat.le_trans (Nat.add_le_add
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ p))
    (Nat.mul_le_mul_left _ q)) ?_)
  rw [mul_left_comm (every d t) a,
      mul_left_comm (marking d t) b, fresh_all h, refreshPay,
      add_mul,←mul_assoc b]
  exact Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (every_pay h))) _

theorem check_bound (a : Covers x d w c t)
    (z : y.diagonal.pages = Archive.blank d)
    (h : calls ≤ 5*d.successes)
    (p : check*meterScale d ≤ refreshBudget d t (4*calls) (d.capacity-y.cursor) +
      Screen.total t d.successes y.diagonal.pages) :
    check ≤ refreshPay d t 20 2 := by
  rw [z] at p
  have t := p.trans (Nat.add_le_add_left (refreshBudget_init a.balance) _)
  refine refresh_total a (show 4*calls ≤ 20*d.successes by omega)
    (show (d.capacity-y.cursor)+d.capacity ≤ 2*d.capacity by omega) (t.trans ?_)
  simp only [refreshBudget,mul_zero,zero_mul,zero_add,mul_add]
  omega

end
end FastLDMI.Blocking.Tree.Tier.Wide
