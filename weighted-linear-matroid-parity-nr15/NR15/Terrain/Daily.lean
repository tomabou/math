import NR15.Terrain.Group
import NR15.Tier.KoDay
import NR15.Flag.CommonPrice
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Terrain


open NR53 NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset NR15.Root NR15.Stairs NR15.Tune
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type} {δ : ℝ}
  {i j k l h m q n w s y g u v r d z : ℕ} {t : Stage F} {a : Design}
  {V : t.Snapshot} {S₀ : Selection t.rows}
local notation "R" => radius t
local notation "G" => a.G (radius t)
local notation "P" => a.P (radius t)
local notation "N" => a.N (radius t) (span t)
local notation "H" => a.H (radius t)
local notation "A" => a.a (radius t) w
local notation "B" => a.B (radius t) w
local notation "M" => a.M (radius t) w
local notation "L" => cap (radius t) w

local notation "λ₀" => pitch a t w d

local notation "b₀" => bid a t w
local notation "C" => G^30 * m
local notation "J" => ((2*(H*H))/A)

open NR15.Root.Solo.Direct

theorem Quota.direct (x : Quota a t w j m)
    (e : 0 < δ) (s : δ ≤ 1) (p : w ≤ 2*v) (r : v*k ≤ m)
    (l : u ≤ 2*k+2*J) :
    regular δ N H (λ₀.width 0) b₀ u ≤ 256*a.allot δ t m := by
  have a₁ := x.width (d:=d) (Nat.zero_le _) (Nat.zero_le _)
  have b := x.both p r
  have c := x.minimum
  have g := x.mass
  have f : 32*(u+1) ≤ 64*(k+(a.d+1)*J)+32 := by
    have h : J ≤ (a.d+1)*J := Nat.le_mul_of_pos_left _ (Nat.succ_pos a.d)
    omega
  have z := Nat.mul_le_mul_left b₀ f
  rw [mul_add b₀ _ 32,mul_left_comm b₀ 64,mul_comm b₀ 32] at z
  have h : H*H*(λ₀.width 0+1)+b₀*(32*(u+1)) ≤ 256*C := by
    rw [mul_add,mul_one]
    omega
  simpa only [Nat.cast_ofNat] using! unit_price e s h

theorem Quota.split (x : Quota a t w j m)
    (e : 0 < δ) (s : δ ≤ 1) (l : i ≤ j+a.D) (u : i ≤ a.d) (b : ℕ) :
    StaticCost.envelope δ N H (λ₀.width i) b 0 ≤ a.allot δ t m :=
  a.covered e s (by rw [mul_zero,add_zero];exact x.width u l)

theorem Quota.common (x : Quota a t w j m)
    (e : 0 < δ) (s : δ ≤ 1) (b : ℕ) :
    Common.price δ λ₀ b ≤ 2*a.allot δ t m := by
  have l := x.width (d:=d) (i:=1) a.dpos (show 1 ≤ j+a.D by have := a.Dpos;omega)
  have f : H*H*(λ₀.width 1+λ₀.width 1)+b*0 ≤ 2*C := by
    rw [mul_add,mul_zero,add_zero];omega
  simpa only [Nat.cast_ofNat] using! unit_price e s f


end NR15.Terrain
