import NR15.Tier.TzLeg
import NR15.Tier.SrWhole
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Small.Screen.Dual.Forecast.Sprint
open NR15.Radius NR15.Chamber
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Observed
open Front Phys Classical Finset
open Postorder.Split Contacts.Remap Branched.Refill Old Sparse
variable {F : Type} [Field F] [DecidableEq F] {n a b : ℕ}
  {ι : Type*} {time : ι → ℝ} {n₀ a₀ b₀ : ι → ℕ}
  {x₀ : ι → Sparse.Input F} {v₀ : ι → Camp F} {u₀ : ι → Sparse.Stage F}
  {s₁ : ι → ℕ → Camp F} {t₁ : ι → ℕ → ℕ}
set_option maxHeartbeats 1200000

def distance (n a b : ℕ) :=
  10 * fuel n a b + ((b:ℝ) + ↑(4*a+2:ℕ)) * Desk.bill n

theorem fuel_le (n a b : ℕ) : fuel n a b ≤ distance n a b :=
  (le_mul_of_one_le_left (zero_le_one.trans (fuel_pos ..)) (show (1:ℝ) ≤ 10 by norm_num)).trans
    (le_add_of_nonneg_right (mul_nonneg (by positivity) (zero_le_one.trans (Desk.bill_pos _))))

theorem room (n a b : ℕ) : allowance n a ≤ distance n a b :=
  (allowance_le ..).trans (fuel_le ..)

theorem distance_pos (n a b : ℕ) : 1 ≤ distance n a b :=
  (fuel_pos ..).trans (fuel_le ..)

theorem fares (n a : ℕ) {m : ℕ} (ticks : ℕ → ℕ) (e : m ≤ 4*a+2) :
    ∑ j ∈ range m, fare n a (ticks j) ≤ distance n a (∑ j ∈ range m,ticks j) := by
  simp only [fare,sum_add_distrib,distance]
  refine add_le_add (Forecast.sum_le n a ticks e) ?_
  rw [← sum_mul,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (Nat.cast_le.mpr e))
    (zero_le_one.trans (Desk.bill_pos n))

theorem paid_begin (x : ι → Paper F × Mem ℤ)
    (s : ∀ i, (x i).1.2.1 = (n₀ i,a₀ i))
    (w : ∀ i, (x i).1.1.1.1.1.width = n₀ i)
    (e : ∀ i, total (x i).1 ≤ 4*a₀ i+2) :
    Paid F x (fun i => encode (begin (x i).1 (x i).2))
      (fun i => allowance (n₀ i) (a₀ i)) := by
  have a := paid_seed x s w e
  have f : Fixed F (fun y : RouteState F × (ℕ × ℕ) =>
    encode (y.1,Vault.emptyLib F y.2.1 y.2.2)) := by circuit
  exact (a.pair Paid.input.fst.snd.fst).seq (f.paid _ (fun _ => Sparse.enough ..))

end NR15.Small.Screen.Dual.Forecast.Sprint
