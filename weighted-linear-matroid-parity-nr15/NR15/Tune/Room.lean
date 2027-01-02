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

local notation "N₀" => v₀.N R s

theorem Gmk (R : ℕ) : 1024 ≤ v₀.G R := (Nat.le_add_left _ _).trans (v₀.big R)

theorem ample (x : R*R ≤ s) : 100*(H₀*H₀) ≤ N₀ := by
  unfold N H
  rw [show 100*(g₀^5*R*(g₀^5*R)) = 100*g₀^10*(R*R) by ring]
  exact Nat.mul_le_mul_left _ x

theorem spare : 100*s ≤ N₀ :=
  Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos (v₀.Gpos R)))

theorem slots (x : R*R ≤ s) (l : n ≤ 2*s) (u : 0 < s) :
    2*(n+H₀*H₀) ≤ N₀ ∧ 13*(n+1) ≤ N₀ ∧ 10*n ≤ N₀ := by
  have := v₀.ample x
  have := v₀.spare (R:=R) (s:=s)
  omega

theorem black (x : r ≤ R*R) (l : 0 < R) : 10000*(r+1) ≤ H₀*H₀ := by
  have a : 200*R ≤ H₀ :=
    Nat.mul_le_mul_right _ ((show 200 ≤ g₀ by have := v₀.Gmk R;omega).trans
      (Nat.le_self_pow (by decide : (5:ℕ) ≠ 0) _))
  have b := Nat.mul_le_mul a a
  rw [show 200*R*(200*R)=40000*(R*R) by ring] at b
  have := Nat.mul_pos l l
  omega

theorem room (t : Stage F) (m : n ≤ 2*span t) :
    let H := v₀.H (radius t)
    let N := v₀.N (radius t) (span t)
    2*(n+H*H) ≤ N ∧ 13*(n+1) ≤ N ∧ 10*n ≤ N := by
  have b := (radius_bound t).2.2
  exact v₀.slots (R:=radius t) (by omega) m (span_pos t)

end Design

end NR15.Tune
