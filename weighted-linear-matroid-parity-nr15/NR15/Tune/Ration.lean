import NR15.Tune.Candidate
import NR15.Tune.Room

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


theorem pow_block : P₀^D₀ ≤ g₀ :=
  (Nat.pow_le_pow_right (v₀.Ppos _) (Nat.le_add_right _ 2)).trans (v₀.poly _)

theorem pow_window (h : i ≤ j+D₀) : Y₀^i ≤ g₀*P₀^j := by
  have y : Y₀ ≤ P₀ := Nat.le_self_pow (by decide) _
  calc
    _ ≤ P₀^(j+D₀) := (Nat.pow_le_pow_left y _).trans (Nat.pow_le_pow_right (v₀.Ppos R) h)
    _ = P₀^D₀*P₀^j := by rw [pow_add, mul_comm]
    _ ≤ _ := Nat.mul_le_mul_right _ v₀.pow_block

theorem scan_est (h : i ≤ j+D₀) :
    H₀*H₀*M₀ i ≤ g₀^30*(R*R*s₀*P₀^j) := by
  calc
    _ ≤ H₀*H₀*(g₀^2*s₀*(g₀*P₀^j)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (v₀.pow_window h))
    _ = g₀^13*(R*R*s₀*P₀^j) := by unfold H; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (v₀.Gpos _) (by decide))

theorem paired_est (l : w ≤ 2*v) : B₀*k ≤ g₀^30*(v*k) := by
  have x : 2 ≤ g₀^25 := (le_trans (by decide : 2 ≤ 1024) (v₀.Gmk R)).trans
    (Nat.le_self_pow (by decide) _)
  calc
    _ ≤ g₀^5*(g₀^25*v)*k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (l.trans (Nat.mul_le_mul_right _ x)))
    _ = _ := by ring

theorem hinge_est (h : i ≤ j+D₀) (tgt : v₀.target R w j ≤ k) :
    H₀*H₀*(M₀ i*M₀ i) ≤ g₀^30*(R*k) := by
  have e : P₀^i ≤ g₀*P₀^j := by
    refine (Nat.pow_le_pow_right (v₀.Ppos _) h).trans ?_
    rw [pow_add, mul_comm]
    exact Nat.mul_le_mul_right _ v₀.pow_block
  rw [v₀.stored_width]
  calc
    _ ≤ H₀*H₀*(g₀^4*(L₀*(g₀*P₀^j))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ e))
    _ = g₀^15*(R*v₀.target R w j) := by unfold H target; ring
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (v₀.Gpos _) (by decide)) (Nat.mul_le_mul_left _ tgt)

theorem whole_est : H₀*H₀*H₀ ≤ g₀^30*(R*R*R) := by
  calc
    _ = g₀^15*(R*R*R) := by unfold H; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (v₀.Gpos _) (by decide))

end Design

end NR15.Tune
