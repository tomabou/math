import NR15.Terrain.Place
import NR15.Tune.Candidate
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

theorem depth_le (q : i ≤ a.d) : 8192*λ₀.height i ≤ λ₀.width i * λ₀.width i := by
  rw [width q,a.stored_width]
  refine (Nat.mul_le_mul_left 8192 (λ₀.window (i:=i))).trans ?_
  change 8192*(64*L*P^i) ≤ _
  rw [← mul_assoc,← mul_assoc,mul_assoc]
  exact Nat.mul_le_mul_right _ ((show 8192*64 ≤ G^2 by
    exact le_trans (by decide) (Nat.pow_le_pow_left (a.Gmk R) 2)).trans
      (Nat.pow_le_pow_right (a.Gpos R) (by decide)))

theorem square (q : i ≤ a.d) (z : 2*(L*P^i) ≤ G*R) :
    2*(λ₀.width i*λ₀.width i) ≤ H := by
  rw [width q,a.stored_width,mul_left_comm]
  exact (Nat.mul_le_mul_left _ z).trans_eq (by unfold Design.H;ring)

theorem Site.safe (e : Site a t w n) (q : i ≤ a.d) (z : 2*(L*P^i) ≤ G*R) :
    Pivot.Space n N H A (a.b R w) (λ₀.width i) := by
  have l := e.limit (d:=d) i
  have := l.side
  have := square (d:=d) q z
  exact ⟨l.room,l.span,l.scale,l.hinge,by omega⟩

theorem Site.early (e : Site a t w n) (q : i ≤ a.D) :
    2*(L*P^i) ≤ G*R := a.short e.rich (positive t) q

theorem Site.pos (e : Site a t w n) : 0 < w :=
  (Nat.zero_le _).trans_lt e.rich

theorem Site.congested (e : Site a t w n) (p : a.target R w j ≤ k)
    (l : k ≤ a.upper R) (u : i ≤ j+a.D) :
    2*(L*P^i) ≤ G*R :=
  a.repriced (positive t) p l u


end NR15.Terrain
