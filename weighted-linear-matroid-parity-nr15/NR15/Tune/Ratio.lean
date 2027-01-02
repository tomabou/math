import NR15.Tune.Scale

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

theorem Dpos : 0 < D₀ := by unfold D;positivity

theorem dpos : 0 < d₀ := Nat.mul_pos v₀.Dpos v₀.Dpos

theorem Klarge : (v₀.c+1024)*(v₀.n+1)*(d₀+1) ≤ C := by
  rw [K,mul_assoc (v₀.ceiling+1),mul_assoc (v₀.ceiling+1)]
  exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem Kpos : 0 < C := by unfold K;positivity

theorem KP (R : ℕ) : v₀.K ≤ v₀.G R :=
  Nat.le_mul_of_pos_right _ (Nat.pow_pos (v₀.Ppos R))

theorem large (R : ℕ) : (v₀.c+1024)*(v₀.n+1)*(d₀+1) ≤ v₀.G R :=
  v₀.Klarge.trans (v₀.KP _)

theorem Gpos (R : ℕ) : 0 < v₀.G R := v₀.Kpos.trans_le (v₀.KP _)

theorem Ypos (R : ℕ) : 0 < v₀.Y R := by unfold Y jump;positivity

theorem big (R : ℕ) : v₀.c+1024 ≤ v₀.G R :=
  ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))).trans (v₀.large R)

theorem ceiling_le : v₀.ceiling ≤ C := by
  have h : 0 < v₀.c+1024 := by omega
  unfold K
  exact (((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ h)).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem poly (R : ℕ) : (v₀.P R)^(D₀+2) ≤ v₀.G R :=
  Nat.le_mul_of_pos_left _ v₀.Kpos

theorem scale_le (h : 0 < R) : P₀^d₀ ≤ g₀ * R :=
  (v₀.scale h).2.trans (Nat.mul_le_mul_right _ (v₀.ceiling_le.trans (v₀.KP _)))

theorem square_le (h : 0 < R) : R ≤ g₀^D₀ := by
  apply (v₀.scale h).1.trans
  rw [d, pow_mul]
  exact Nat.pow_le_pow_left ((Nat.pow_le_pow_right (v₀.Ppos _) (Nat.le_add_right ..)).trans
    (v₀.poly _)) _

theorem Y_bound (h : 0 < R) : Y₀^d₀ * Y₀^d₀ ≤ g₀ * R := by
  rw [← sq,← pow_mul,mul_comm d₀,pow_mul]
  exact v₀.scale_le h

end Design


end NR15.Tune
