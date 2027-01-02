import NR15.Terrain.Group
import NR15.Terrain.Mass
import NR15.Terrain.Delay
import NR15.Flag.ActivateFee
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

theorem back_age (v : Site a t w n)
    (s : Stack.Safe a.d m E) (b : m ≤ w / 4 + 1)
    (x : Stack.Flow a.d E E₁ (a.d+1) e) : e ≤ H := by
  obtain ⟨l,f⟩ := huge a t
  have r := positive t
  have m₀ : a.d+3 ≤ G := by omega
  have m₁ : m+1 ≤ G*R := by
    have q := Nat.mul_le_mul_right R (show 2*a.n+2 ≤ G by omega)
    rw [add_mul,mul_assoc] at q
    have u := v.few
    omega
  have h := Nat.mul_le_mul m₀ m₁
  rw [mul_add,mul_one] at h
  have g : G*(G*R) ≤ H := by
    rw [← mul_assoc,← pow_two]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (a.Gpos _) (by decide))
  unfold Stack.Safe at s
  unfold Stack.Flow at x
  omega

theorem back_index (v : Floor a t w n d) (l : k ≤ (a.d+1)*d) : k ≤ H*H := by
  have m := (huge a t).2
  have q := v.rank.trans (Nat.mul_le_mul_left _ (radius_bound t).1)
  have h : (a.d+1)*2 ≤ G^10 :=
    le_trans (by omega : (a.d+1)*2 ≤ G) (Nat.le_self_pow (by decide) _)
  apply l.trans
  apply (Nat.mul_le_mul_left _ q).trans
  rw [← mul_assoc]
  refine (Nat.mul_le_mul_right _ h).trans_eq ?_
  unfold Design.H;ring

theorem back_group : bid a t w*((a.d+1)*J) ≤ H*H*H := by
  have r := positive t
  have g : G^3 ≤ H :=
    (Nat.pow_le_pow_right (a.Gpos _) (by decide : 3 ≤ 5)).trans
      (Nat.le_mul_of_pos_right _ r)
  exact group_price.trans ((Nat.mul_le_mul_right _ g).trans_eq (mul_comm _ _))

theorem back_total (v : Floor a t w n d) (l : k ≤ (a.d+1)*d) (p : e ≤ H) :
    H*H*(H+e)+bid a t w*(128*(k+(a.d+1)*J)) ≤ G^30*(R*R*R) := by
  have x := Nat.mul_le_mul_left (H*H) p
  have y : bid a t w*k ≤ H*H*H :=
    (Nat.mul_le_mul bid_small (back_index v l)).trans_eq (mul_comm _ _)
  have z := back_group (a:=a) (t:=t) (w:=w)
  have g : 258*(H*H*H) ≤ G^30*(R*R*R) := by
    have q : 258*G^15 ≤ G^30 := by
      have c := a.Gmk R
      exact (Nat.mul_le_mul_right _ (show 258 ≤ G by omega)).trans
        ((pow_succ' G 15).symm.trans_le (Nat.pow_le_pow_right (a.Gpos _) (by decide)))
    refine le_trans ?_ (Nat.mul_le_mul_right _ q)
    exact le_of_eq (by unfold Design.H;ring)
  rw [mul_add (H*H),mul_left_comm (bid a t w),mul_add (bid a t w)]
  omega

end NR15.Terrain

