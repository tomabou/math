import NR15.Terrain.Rush
import NR15.Tier.McDay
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

open NR15.Root.Cargo NR15.Root.Solo

theorem Quota.deep (x : Quota a t w j m)
    (p : w ≤ 2*v) (r : v*k ≤ m) (z : i ≤ a.d) (y : i ≤ j+a.D)
    (g : a.target R w j ≤ l) (b : R*l ≤ m) :
    b₀*(2*k+Pop.totalCost λ₀ i k) ≤ 263*C := by
  have f := extra_group (d:=d) z y g b
  have d₁ := x.ceiling (d:=d) p r
  have d₂ := flips (a:=a) (t:=t) p r
  have u : b₀*(5*(a.d+1)*J*(λ₀.depth i+1)) =
      5*(b₀*((a.d+1)*J)*(λ₀.depth i+1)) := by ring
  change b₀*(2*k+(Pop.ceiling λ₀ k+5*(a.d+1)*J*(λ₀.depth i+1))) ≤ _
  rw [mul_add,mul_add b₀ (Pop.ceiling ..),u,mul_left_comm b₀ 2]
  omega

theorem Quota.restore (x : Quota a t w j m)
    (e : 0 < δ) (s : δ ≤ 1)
    (p : w ≤ 2*v) (r : v*k ≤ m) (z : i+1 ≤ a.d) (y : i+1 ≤ j+a.D)
    (q : Prop) [Decidable q] (hot : q → a.target R w j ≤ l) (b : R*l ≤ m) :
    Restore.tariff δ λ₀ i b₀ (2*k) (Pop.totalCost λ₀ i k) q ≤ 265*a.allot δ t m := by
  have d₁ := x.width (d:=d) z y
  have p₀ : i ≤ a.d := by omega
  have p₁ : i ≤ j+a.D := by omega
  unfold Restore.tariff
  split
  next u =>
    have d₂ := x.deep (d:=d) p r p₀ p₁ (hot u) b
    have d₃ : H*H*(λ₀.width i*λ₀.width i) ≤ C := by
      rw [Terrain.width p₀];exact a.hinge_est p₁ (hot u) |>.trans (Nat.mul_le_mul_left _ b)
    have g₁ : H*H*(λ₀.width (i+1)+λ₀.width i*λ₀.width i)+b₀*(2*k+Pop.totalCost λ₀ i k) ≤ 265*C :=
      by rw [mul_add];omega
    simpa only [Nat.cast_ofNat] using! unit_price e s g₁
  · have g₁ : H*H*λ₀.width (i+1)+b₀*0 ≤ 265*C := by rw [mul_zero,add_zero];omega
    simpa only [Nat.cast_ofNat] using! unit_price e s g₁


end NR15.Terrain
