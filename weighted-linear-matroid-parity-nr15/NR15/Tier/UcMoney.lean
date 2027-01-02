import NR15.Tier.UcHours
import NR15.Tier.TzPath
import NR15.Tier.UbBuild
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

def money (n a e : ℕ) := 10000000 * Observed.rate n a * ((e:ℝ)+1)

theorem rate_money (n a e : ℕ) : Observed.rate n a ≤ money n a e :=
  (le_mul_of_one_le_left (zero_le_one.trans (rate_pos ..))
    (show (1:ℝ) ≤ 10000000 by norm_num)).trans
    (le_mul_of_one_le_right (mul_nonneg (by norm_num) (zero_le_one.trans (rate_pos ..)))
      (by simp))

theorem enough (n a e : ℕ) : 1 ≤ money n a e := (rate_pos ..).trans (rate_money ..)

theorem bill_le (n : ℕ) :
    Desk.bill n ≤ (2*(n:ℝ)+2) * (3*(logFactor n:ℝ)+1) := by
  unfold Desk.bill Flag.Merge.price
  push_cast
  gcongr
  exact_mod_cast logFactor_scale (n:=n) (k:=2) (m:=2*n) le_rfl

theorem distance_le {m e : ℕ} (n : ℕ) (t : m ≤ hours a e) :
    distance n a m ≤ money n a e := by
  have v : (m:ℝ) ≤ 250000*((a:ℝ)+1)*((e:ℝ)+1) := by
    exact_mod_cast t.trans (hours_le a e)
  unfold distance fuel allowance
  push_cast
  have p : 0 ≤ Desk.bill n := zero_le_one.trans (Desk.bill_pos _)
  have g : 0 ≤ areaCost n a := zero_le_one.trans (area_room ..).1
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right v g)) (by norm_num))
    (mul_le_mul (add_le_add v le_rfl) (bill_le n) p (by positivity))).trans ?_
  unfold money Observed.rate areaCost
  rw [← sub_nonneg];ring_nf;positivity

theorem cost_le {m e : ℕ} {x : Vault.Library F} (h : Vault.extent x = n)
    (t : Vault.rounds x ≤ 2*m) (v : m ≤ hours a e) :
    Page.cost x ≤ money n a e := by
  have r : (Vault.rounds x:ℝ) ≤ 2*(250000*((a:ℝ)+1)*((e:ℝ)+1)) := by
    exact_mod_cast t.trans (Nat.mul_le_mul_left _ (v.trans (hours_le a e)))
  unfold Page.cost Page.size
  rw [h]
  push_cast
  refine (add_le_add (add_le_add (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left r (by positivity))) r)
    le_rfl) le_rfl).trans ?_
  unfold money Observed.rate
  rw [← sub_nonneg];ring_nf;positivity

end NR15.Small.Screen.Dual.Forecast.Sprint
