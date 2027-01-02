import NR15.Tune.Limit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tune

open NR53 NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type} {δ : ℝ}
  {i j k h m q n R w s y g u v r : ℕ} {t : Stage F}

namespace Design
variable (v₀ : Design)
local notation "Y₀" => v₀.Y R
local notation "P₀" => v₀.P R
local notation "g₀" => v₀.G R
local notation "C" => v₀.K
local notation "d₀" => v₀.d
local notation "D₀" => v₀.D
local notation "A₀" => v₀.a R w
local notation "H₀" => v₀.H R
local notation "M₀" => v₀.M R w
local notation "B₀" => v₀.B R w
local notation "b₀" => v₀.b R w
local notation "s₀" => side R w
local notation "L₀" => cap R w

def target (R w j : ℕ) := R * cap R w * v₀.P R ^ j

def upper (R : ℕ) := v₀.c * (d₀+1) * (R*R)

theorem upper_lt : v₀.c*(d₀+1) ≤ g₀ :=
  (Nat.mul_le_mul_right _ ((Nat.le_add_right _ 1024).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))).trans (v₀.large R)

theorem trials (r : 0 < R) : v₀.upper R ≤ v₀.f R ^ D₀ := by
  have b := v₀.square_le r
  have m := Nat.mul_le_mul (v₀.upper_lt (R:=R)) (Nat.mul_le_mul b b)
  refine m.trans ?_
  unfold f
  rw [← pow_add, ← pow_mul]
  have h := v₀.Dpos
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (v₀.Gpos _) (by omega)

theorem reserve : 2*(v₀.c*(d₀+1))*P₀^D₀ ≤ g₀ := by
  have a : 2*v₀.c ≤ (v₀.c+1024)*P₀^2 := by
    have h : 2 ≤ P₀^2 := (show 2 ≤ P₀ from (le_trans (show 2 ≤ v₀.jump^2 by
      exact (show 2 ≤ v₀.jump by unfold jump;omega).trans (Nat.le_self_pow (by decide) _)) (v₀.Plarge _))).trans
        (Nat.le_self_pow (by decide) _)
    rw [mul_comm 2]; exact Nat.mul_le_mul (Nat.le_add_right _ _) h
  have b := Nat.mul_le_mul_right (P₀^D₀) (Nat.mul_le_mul_right (d₀+1) a)
  rw [mul_assoc 2] at b
  refine b.trans ?_
  calc
    _ = (v₀.c+1024)*(d₀+1)*P₀^(D₀+2) := by rw [pow_add];ring
    _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))).trans v₀.Klarge)

theorem repriced (r : 0 < R) (c : v₀.target R w j ≤ k) (p : k ≤ v₀.upper R)
    (u : i ≤ j+D₀) : 2*(L₀*P₀^i) ≤ g₀*R := by
  have m : L₀*P₀^j ≤ v₀.c*(d₀+1)*R := by
    apply le_of_mul_le_mul_left _ r
    rw [← mul_assoc]
    exact (c.trans p).trans_eq (by unfold upper;ring)
  calc
    _ ≤ 2*(L₀*P₀^(j+D₀)) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (v₀.Ppos _) u))
    _ = 2*((L₀*P₀^j)*P₀^D₀) := by rw [pow_add];ring
    _ ≤ 2*((v₀.c*(d₀+1)*R)*P₀^D₀) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ m)
    _ = (2*(v₀.c*(d₀+1))*P₀^D₀)*R := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ v₀.reserve

end Design

end NR15.Tune
