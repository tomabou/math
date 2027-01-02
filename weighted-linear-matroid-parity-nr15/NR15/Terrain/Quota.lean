import NR15.Terrain.Mass
import NR15.Terrain.Bid
import NR15.Tune.Envelope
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

/-- The same numerical allowance may be used by all uniformly bounded
subroutines of the day. Their total is accounted for by Paced composition. -/
structure Quota (a : Design) (t : Stage F) (w j m : ℕ) : Prop where
  standard : radius t*radius t*side (radius t) w*a.P (radius t)^j ≤ m

theorem Quota.base (x : Quota a t w j m) : R*R ≤ m := by
  have e := Nat.le_mul_of_pos_right (R*R) (show 0 < side R w from Nat.succ_pos _)
  exact (e.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (a.Ppos _)))).trans x.standard

theorem Quota.pos (x : Quota a t w j m) : 0 < m :=
  (Nat.mul_pos (positive t) (positive t)).trans_le x.base

theorem Quota.scan (x : Quota a t w j m) (e : i ≤ j+a.D) : H*H*M i ≤ C :=
  (a.scan_est e).trans (Nat.mul_le_mul_left _ x.standard)

theorem Quota.width (x : Quota a t w j m) (q : i ≤ a.d) (e : i ≤ j+a.D) :
    H*H*λ₀.width i ≤ C := by rw [Terrain.width q];exact x.scan e

theorem stamps (h : R*R*k ≤ m) : H*H*k ≤ C := by
  rw [show H*H*k = G^10*(R*R*k) by unfold Design.H;ring]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (a.Gpos _) (by decide)) h

theorem Quota.mass (x : Quota a t w j m) : H*H ≤ C :=
  (mul_one (H*H)).symm.le.trans (stamps (by rw [mul_one];exact x.base))

theorem Quota.minimum (x : Quota a t w j m) : b₀ ≤ C :=
  bid_small.trans ((Nat.le_mul_of_pos_left _ (Nat.mul_pos
    (Nat.pow_pos (a.Gpos _)) (positive _))).trans x.mass)

theorem flips (s : w ≤ 2*v) (d : v*k ≤ m) : b₀*k ≤ C :=
  (Nat.mul_le_mul_right _ bid_le).trans ((a.paired_est s).trans (Nat.mul_le_mul_left _ d))

theorem unit_price (e : 0 < δ) (v : δ ≤ 1) {q₁ b₁ : ℕ}
    (r : H*H*u+b₁*k ≤ q₁*C) :
    StaticCost.envelope δ N H u b₁ k ≤ (q₁:ℝ)*a.allot δ t m := by
  have g := a.covered (t:=t) (l:=q₁*m) («M»:=u) («B»:=b₁) (k:=k) e v
    (r.trans_eq (mul_left_comm _ _ _))
  rw [Design.allot,Nat.cast_mul] at g
  exact g.trans_eq (mul_left_comm _ _ _)


end NR15.Terrain
