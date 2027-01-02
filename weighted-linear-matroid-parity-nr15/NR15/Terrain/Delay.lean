import NR15.Terrain.Range
import NR15.Gross.Area
import NR15.Tune.Depth
import NR15.Boundary.Charge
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


def multiplier (a : Design) :=
  ((36*100*(a.K*a.ceiling)^10+1)*(2*11))*72001

theorem growth (e : a.Ready δ) (t : Stage F) :
    a.G (radius t) ≤ (a.K*a.ceiling)*span t := by
  have hd : a.D + 2 ≤ a.d := by
    have l := e.deep
    have y := Nat.mul_le_mul_right a.D (show 2 ≤ a.D by omega)
    unfold Design.d;omega
  have r := positive t
  have s := (radius_bound t).2.2
  have m := Nat.le_mul_of_pos_left (radius t) r
  unfold Design.G
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (a.Ppos _) hd).trans
    (((a.scale r).2).trans (Nat.mul_le_mul_left _ (by omega))))

theorem delay (e : a.Ready δ) (t : Stage F) :
    logFactor (36*a.N (radius t) (span t)) ≤ multiplier a*t.limit 1 := by
  have h : 36*a.N (radius t) (span t) ≤ (36*100*(a.K*a.ceiling)^10)*(span t)^11 := by
    unfold Design.N
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (growth e t) 10)))).trans_eq ?_
    ring
  have v : (span t)^11+2 ≤ (span t+2)^11 := by
    have x := Nat.pow_lt_pow_left (Nat.lt_succ_self (span t)) (by decide : 11 ≠ 0)
    have y := Nat.pow_lt_pow_left (Nat.lt_succ_self (span t+1)) (by decide : 11 ≠ 0)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.succ_le_of_lt x) y)
  have y := Gross.log_bound v (by decide)
  have r := (logFactor_mono (show span t ≤ 200*span t by omega)).trans (Boundary.lag_le t)
  unfold multiplier
  rw [mul_assoc _ 72001,mul_assoc _ (2*11)]
  exact (logFactor_scale h).trans
    (Nat.mul_le_mul_left _ (y.trans (Nat.mul_le_mul_left _ r)))

theorem delay' (e : a.Ready δ) (t : Stage F) :
    logFactor (a.N (radius t) (span t)) ≤ multiplier a*t.limit 1 :=
  (logFactor_mono (Nat.le_mul_of_pos_left _ (by decide : 0 < 36))).trans (delay e _)


end NR15.Terrain
