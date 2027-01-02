import NR15.Flag.ExitBudget
import NR15.Terrain.Rise
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000
noncomputable section
namespace NR15.Terrain
open NR53 NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset NR15.Root NR15.Stairs NR15.Tune NR15.Payments
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {δ : ℝ}
  {d i j k n e w m : ℕ} {E E₁ : Mem ℕ} {t : Stage F} {a : Design}
local notation "R" => radius t
local notation "G" => a.G (radius t)
local notation "H" => a.H (radius t)
local notation "J" => ((2*(H*H))/(a.a (radius t) w))

theorem pop_safe (v : Site a t w n)
    (s : Stack.Safe a.d m E) (b : m ≤ w / 4 + 1) (le : i ≤ a.d)
    (x : Stack.Flow a.d E E₁ i e) : E₁ i ≤ H*H/4 := by
  have y : Stack.Flow a.d E Stack.empty (a.d+1) (E₁ i) := by
    unfold Stack.Flow at *
    rw [Stack.pool_empty,zero_add]
    have h := Stack.le_pool E₁ (show i < a.d+2 by omega)
    omega
  have k := back_age v s b y
  apply Nat.le_div_iff_mul_le (by decide : 0 < 4) |>.mpr
  exact Nat.mul_le_mul k ((show 4 ≤ G by have := a.Gmk R;omega).trans
    ((Nat.le_self_pow (by decide : 5 ≠ 0) _).trans (Nat.le_mul_of_pos_right _ (positive t))))

end NR15.Terrain

