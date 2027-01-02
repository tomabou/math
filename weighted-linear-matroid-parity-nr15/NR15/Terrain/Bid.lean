import NR15.Terrain.Height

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

/-- Cap the price parameter at H when the initial population exceeds R. -/
def bid (a : Design) (t : Stage F) (w : ℕ) :=
  min (a.B (radius t) w) (a.H (radius t))

theorem bid_le : bid a t w ≤ B := min_le_left _ _
theorem bid_small : bid a t w ≤ H := min_le_right _ _

theorem Site.cap (x : Site a t w n) : 4*A+14 ≤ bid a t w := by
  have e := a.a_ge («R»:=R) x.pos
  have g := a.Gmk R
  have le : 64*A ≤ B :=
    (Nat.mul_le_mul_right _ (show 64 ≤ G by omega)).trans_eq
      (by unfold Design.a Design.B;ring)
  exact le_min (by omega) x.top.hinge

theorem Site.price (x : Site a t w n) : a.b R w+1 ≤ bid a t w := by
  have := a.b_le («R»:=R) x.pos
  have := x.cap
  omega

theorem Site.product (x : Site a t w n) : H ≤ A*A := by
  calc
    _ ≤ G^5*(w*w) := Nat.mul_le_mul_left _ (Design.rank_sq x.rich)
    _ ≤ G^8*(w*w) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (a.Gpos _) (by decide))
    _ = _ := by unfold Design.a;ring

theorem Site.large (x : Site a t w n) : H ≤ bid a t w*bid a t w := by
  have m : A ≤ bid a t w := by have := x.cap;omega
  exact x.product.trans (Nat.mul_le_mul m m)

theorem Site.right (x : Site a t w n) (i : ℕ) : H ≤ A*λ₀.width i := by
  by_cases h : i ≤ a.d
  · rw [width h]
    calc
      _ ≤ G^5*(w*side R w) := Nat.mul_le_mul_left _ (Design.side_len x.pos).2
      _ ≤ G^6*(w*side R w) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (a.Gpos _) (by decide))
      _ = A*(G^2*side R w*1) := by unfold Design.a;ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.pow_pos (a.Ypos _)))
  · rw [show λ₀.width i = H from ite_eq_right h]
    exact Nat.le_mul_of_pos_left _ ((a.Gpos _).trans_le (a.a_ge x.pos))

theorem Site.enough (x : Site a t w n) (i : ℕ) : H ≤ bid a t w*λ₀.width i := by
  have m : A ≤ bid a t w := by have := x.cap;omega
  exact (x.right (d:=d) i).trans (Nat.mul_le_mul_right _ m)


end NR15.Terrain
