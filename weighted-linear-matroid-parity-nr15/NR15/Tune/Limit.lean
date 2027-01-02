import NR15.Tune.Side
import NR15.Tune.Hinge
import NR15.Root.MdTilt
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

open NR15.Root
local notation "N₀" => v₀.N R s

theorem usable (x : 2*(n+H₀*H₀) ≤ N₀) (l : w ≤ 2*(v₀.n*R))
    (e : cutoff R < w) (r : 0 < R) (u : i ≤ d₀) :
    Tilt.Limit n N₀ H₀ A₀ b₀ (M₀ i) := by
  have z := v₀.small_side (show 0 < w by omega) l
  exact ⟨x,by unfold b; omega,v₀.enough _,z.1,z.2,v₀.stretch e r u⟩

theorem full (x : Tilt.Limit n N₀ H₀ A₀ b₀ (M₀ i)) :
    Tilt.Limit n N₀ H₀ A₀ b₀ H₀ :=
  ⟨x.room,x.span,x.scale.trans (Nat.mul_le_mul x.small x.small),x.hinge,x.side,le_rfl⟩

theorem pivot (x : Tilt.Limit n N₀ H₀ A₀ b₀ (M₀ i))
    (z : 2*(L₀*P₀^i) ≤ g₀*R) :
    Pivot.Space n N₀ H₀ A₀ b₀ (M₀ i) := by
  have e : 2*(M₀ i*M₀ i) ≤ H₀ := by
    rw [v₀.stored_width, mul_left_comm]
    exact (Nat.mul_le_mul_left _ z).trans_eq (by unfold H;ring)
  have := x.side
  exact ⟨x.room,x.span,x.scale,x.hinge,by omega⟩

theorem stock (R : ℕ) : (v₀.c+1024)*(d₀+1)*(v₀.P R)^D₀ ≤ v₀.G R := by
  have a : (v₀.c+1024)*(d₀+1) ≤ C :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))).trans v₀.Klarge
  exact Nat.mul_le_mul a (Nat.pow_le_pow_right (v₀.Ppos R) (Nat.le_add_right _ _))

theorem short (e : cutoff R < w) (r : 0 < R) (u : i ≤ D₀) :
    2*(L₀*P₀^i) ≤ g₀*R := by
  rw [← mul_assoc]
  calc
    _ ≤ 2*(4*R)*P₀^D₀ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (cap_le e r))
      (Nat.pow_le_pow_right (v₀.Ppos R) u)
    _ = 8*P₀^D₀*R := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ ((show 8 ≤ v₀.c+1024 by omega).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))).trans (v₀.stock R))

end Design

end NR15.Tune
