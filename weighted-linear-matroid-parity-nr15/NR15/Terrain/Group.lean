import NR15.Terrain.Quota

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

theorem factor_price : B = G*A := by unfold Design.B Design.a;ring

theorem group_price : b₀ * ((a.d+1)*J) ≤ G^3*(H*H) := by
  have e : A*J ≤ 2*(H*H) := Nat.mul_div_le _ _
  have f := (a.extra R).2
  have v := a.Gmk R
  calc
    _ ≤ G*A*((a.d+1)*J) := Nat.mul_le_mul_right _ (bid_le.trans_eq factor_price)
    _ = G*(a.d+1)*(A*J) := by ring
    _ ≤ G*G*(2*(H*H)) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) e
    _ = (G*G*2)*(H*H) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ (show 2 ≤ G by omega)).trans_eq (by ring))

theorem Quota.groups (x : Quota a t w j m) : b₀*((a.d+1)*J) ≤ C := by
  refine group_price.trans ?_
  rw [show G^3*(H*H) = G^13*(R*R) by unfold Design.H;ring]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (a.Gpos _) (by decide)) x.base

theorem Quota.both (x : Quota a t w j m) (s : w ≤ 2*v) (e : v*k ≤ m) :
    b₀*(k+(a.d+1)*J) ≤ 2*C := by
  rw [mul_add,two_mul (C)]
  exact Nat.add_le_add (flips s e) x.groups

theorem paid_hinge (e : i ≤ j+a.D) (g : a.target R w j ≤ l) (r : R*l ≤ m) :
    G^3*(H*H)*(M i*M i) ≤ C := by
  have h : P^i ≤ G*P^j := by
    refine (Nat.pow_le_pow_right (a.Ppos _) e).trans ?_
    rw [pow_add, mul_comm]
    exact Nat.mul_le_mul_right _ a.pow_block
  rw [a.stored_width]
  calc
    _ ≤ G^3*(H*H)*(G^4*(L*(G*P^j))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h))
    _ = G^18*(R*a.target R w j) := by unfold Design.H Design.target;ring
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (a.Gpos _) (by decide))
      ((Nat.mul_le_mul_left _ g).trans r)

theorem extra_group (q : i ≤ a.d) (e : i ≤ j+a.D) (g : a.target R w j ≤ l) (r : R*l ≤ m) :
    b₀*((a.d+1)*J)*(λ₀.depth i + 1) ≤ C := by
  refine le_trans ?_ (paid_hinge e g r)
  have s := depth_le (t:=t) (d:=d) (w:=w) q
  rw [Terrain.width q] at s
  have p := a.enough (w:=w) («R»:=R) i
  unfold Pitch.depth
  exact Nat.mul_le_mul group_price (by omega)


end NR15.Terrain
