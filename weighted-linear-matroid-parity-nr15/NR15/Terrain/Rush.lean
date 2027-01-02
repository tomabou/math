import NR15.Terrain.Group
import NR15.Root.MdPopSeries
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

open NR15.Root.Cargo

theorem Quota.ceiling (x : Quota a t w j m) (p : w ≤ 2*v) (r : v*k ≤ m) :
    b₀*Pop.ceiling λ₀ k ≤ 256*C := by
  change b₀*(128*(k+(a.d+1)*J)) ≤ _
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left _ (x.both p r)).trans_eq (by rw [← mul_assoc];rfl)

theorem Quota.opening (x : Quota a t w j m) (e : 0 < δ) (s : δ ≤ 1)
    (p : w ≤ 2*v) (r : v*k ≤ m) (z : i ≤ a.d) (y : i ≤ j+a.D) (b : R*R*l ≤ m) :
    Cargo.opening δ N H (λ₀.width i) l b₀ (Pop.ceiling λ₀ k) ≤ 1024*a.allot δ t m := by
  have v₁ := x.width (d:=d) z y
  have v₂ := stamps (a:=a) b
  have v₃ := x.ceiling (d:=d) p r
  have g : H*H*(λ₀.width i+l) + b₀*Pop.ceiling λ₀ k ≤ 258*C := by rw [mul_add];omega
  refine (mul_le_mul_of_nonneg_left (unit_price e s g) (by norm_num : (0:ℝ) ≤ 3)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (a.nn e _) (by positivity))


end NR15.Terrain
