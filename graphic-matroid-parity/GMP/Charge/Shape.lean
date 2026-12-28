import GMP.Mid.Window
import GMP.Press.Funding

/-!
# The clipped capacity for corrected batches

The quota limits cumulative work, while the square bound permits
all height-dependent coupons to be funded at opening.
-/

namespace GMP.Charge

open GMP.Panels GMP.Queries GMP.Structures
open GMP.Panels.FrozenChart (batchWidth)
open GMP.Records.Estimate (budget)
open GMP.Records.Middle (threes)
open GMP.Search GMP.Search.Ordered.Input

variable {n m k r d : ℕ}

variable (sh : Budget.Shape n m k) (range : Shelf.Mode.Range .third n (2*k+1))

include sh range

theorem quota : Capped.cap n k ≤ Time.cap n (2*k+1) (2/5) :=
  (Capped.j3 sh.vertices (Nat.succ_pos _) range.1 range.2).2.trans_le
    (Capped.j3_le_quota _ _)

theorem square : Capped.cap n k * (2*k+1)^2 ≤ n := by
  have eq : Capped.cap n k = Capped.j3Cap n (2*k+1) :=
    (Capped.j3 sh.vertices (Nat.succ_pos _) range.1 range.2).2
  rw [eq]
  exact Capped.j3_square _ _

theorem capacity : Capped.cap n k * (2*k+1) ≤ n :=
  (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 2 ≠ 0) (2*k+1))).trans
    (square sh range)

theorem coupons (fee : d ≤ r*((2*k+1)*Time.width n)) :
    Press.advance (Capped.cap n k) k d ≤ (4*r)*(m*Time.width n) :=
  Press.allowance sh (square sh range) fee

end GMP.Charge
