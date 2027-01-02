import NR15.Tune.Ratio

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

theorem extra (R : ℕ) :
    1024 * (v₀.n+1) ≤ v₀.G R ∧ 1024 * (d₀+1) ≤ v₀.G R := by
  have m := v₀.large R
  exact ⟨((Nat.mul_le_mul_right _ (Nat.le_add_left 1024 v₀.c)).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))).trans m,
    (Nat.mul_le_mul_right _ ((Nat.le_add_left 1024 v₀.c).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))).trans m⟩

theorem reach (l : w ≤ 2*(v₀.n*R)) : 64*A₀ ≤ H₀ := by
  have a := (v₀.extra R).1
  have m := (Nat.mul_le_mul_right R (show 128*v₀.n ≤ g₀ by omega))
  have x : 64*w ≤ g₀*R := by
    rw [mul_assoc] at m
    omega
  calc
    _ = g₀^4*(64*w) := by unfold Design.a; ring
    _ ≤ g₀^4*(g₀*R) := Nat.mul_le_mul_left _ x
    _ = _ := by unfold H; ring

theorem a_ge (p : 0 < w) : g₀ ≤ A₀ :=
  (Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) _).trans (Nat.le_mul_of_pos_right _ p)

theorem b_le (p : 0 < w) : b₀+1 ≤ 2*A₀ := by
  have z := (v₀.extra R).2
  have x := v₀.a_ge p (R:=R)
  unfold b
  omega

theorem small_side (p : 0 < w) (l : w ≤ 2*(v₀.n*R)) :
    4*A₀+14 ≤ H₀ ∧ 2*(4*(b₀+1)+5) ≤ H₀ := by
  have z := v₀.reach l
  have x := v₀.a_ge p (R:=R)
  have y := v₀.b_le p (R:=R)
  have := v₀.Gpos R
  omega

theorem div_scale (i : ℕ) : g₀^2 ≤ M₀ i := by
  exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (v₀.Ypos R)))

theorem enough (i : ℕ) : 4*(b₀+1-A₀)+24 ≤ M₀ i * M₀ i := by
  have l := (v₀.extra R).2
  have g : g₀ ≤ M₀ i := (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _).trans
    (v₀.div_scale (R:=R) (w:=w) i)
  unfold b
  exact (show _ ≤ M₀ i by omega).trans (Nat.le_mul_of_pos_right _ (by omega))

end Design

end NR15.Tune
