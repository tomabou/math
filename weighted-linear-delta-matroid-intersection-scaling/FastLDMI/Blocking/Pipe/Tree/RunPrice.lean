import FastLDMI.Blocking.Pipe.Tree.Missed

/-! The preparatory, scanning and restoration prices add up on the same invocation. -/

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

def repairFee (C k N : ℕ) := (202000*C+2*expense k+1000)*(N+1)

theorem price_split {i a j : ℕ} (v : 0 < i) (h : a+1 ≤ i) (e : j+1 ≤ i) :
    costRate k N * (a+1) + recoveryRate k N * (j+1) +
      repairFee C k N * j + 10000*(N+1) ≤ volumePrice C k N*i := by
  have f := Nat.mul_le_mul_left (costRate k N) h
  have g := Nat.mul_le_mul_left (recoveryRate k N) e
  have w := Nat.mul_le_mul_left (repairFee C k N) ((Nat.le_succ j).trans e)
  have r := Nat.le_mul_of_pos_right (10000*(N+1)) v
  rw [show volumePrice C k N =
    costRate k N + recoveryRate k N + repairFee C k N + 10000*(N+1) from rfl]
  simp only [add_mul]
  omega

theorem run_price {openCost answerCost branchCost remaining paidJobs advances count
    diag old new price : ℕ}
    (a : t ≤ costRate k d.capacity * (advances+1))
    (b : openCost ≤ 600*d.capacity + 300)
    (u : advances+1 ≤ price) (w : paidJobs+1 ≤ price)
    (m : answerCost + remaining ≤ diag)
    (v : branchCost + new ≤ remaining + old +
      recoveryRate k d.capacity*(paidJobs+1) + repairFee C k d.capacity*paidJobs +
      updates d C count + 5000*(d.capacity+1)) :
    shiftTime t openCost answerCost branchCost + new ≤
      diag + old + volumePrice C k d.capacity*price + updates d C count := by
  have h := price_split (C:=C) (k:=k) (N:=d.capacity) (by omega : 0 < price) u w
  unfold shiftTime
  scalar_charges

end
end FastLDMI.Blocking.Tree
