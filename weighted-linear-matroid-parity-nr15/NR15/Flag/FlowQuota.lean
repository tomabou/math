import NR15.Flag.ExitBudget
import NR15.Terrain.Daily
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

theorem Quota.large (x : Quota a t w j m) (dt : 0 < δ) (le : δ ≤ 1) :
    (a.N R (span t):ℝ)*G^30 ≤ a.allot δ t m :=
  (a.allotted dt le).trans (le_mul_of_one_le_right (a.nn dt _)
    (show 1 ≤ (m:ℝ) by exact_mod_cast x.pos))

theorem Quota.volume (x : Quota a t w j m) (dt : 0 < δ) (le : δ ≤ 1) :
    (a.N R (span t):ℝ) ≤ a.allot δ t m :=
  le_trans (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (show 1 ≤ (G:ℝ) by exact_mod_cast a.Gpos _))) (x.large dt le)

theorem Quota.radius_le (x : Quota a t w j m) (dt : 0 < δ) (le : δ ≤ 1) :
    (radius t : ℝ) ≤ a.allot δ t m := by
  refine le_trans (Nat.cast_le.mpr ?_) (x.volume dt le)
  have p := (radius_bound t).2.2
  have q := Nat.le_mul_of_pos_left (radius t) (positive t)
  exact q.trans ((Nat.le_add_left _ _).trans (p.trans ((Nat.le_mul_of_pos_left _
    (by decide : 0 < 100)).trans a.spare)))

theorem Quota.one (x : Quota a t w j m) (dt : 0 < δ) (le : δ ≤ 1) :
    1 ≤ a.allot δ t m :=
  le_trans (by exact_mod_cast positive t) (x.radius_le dt le)

theorem Quota.limit (x : Quota a t w j m) (dt : 0 < δ) (le : δ ≤ 1) (z : i ≤ a.d+1) :
    (i:ℝ) ≤ a.allot δ t m := by
  refine le_trans (Nat.cast_le.mpr ?_) (x.volume dt le)
  have h : a.d+1 ≤ G := (Nat.le_mul_of_pos_left _ (by positivity)).trans (a.large _)
  have g : G ≤ H :=
    (Nat.le_self_pow (by decide : 5 ≠ 0) _).trans (Nat.le_mul_of_pos_right _ (positive t))
  have p := (a.room (n:=0) t (Nat.zero_le _)).1
  exact (z.trans h).trans (g.trans
    ((Nat.le_mul_of_pos_left _ (show 0 < H by omega)).trans (by omega)))

end NR15.Terrain

