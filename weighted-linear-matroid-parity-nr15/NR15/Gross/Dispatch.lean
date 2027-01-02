import NR15.Gross.Area
import NR15.Boat.Fare
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Gross


open NR53
open scoped Classical
variable {N R H m n d W j l h r b k w u v Q B A M Z t y : ℕ}
  {δ : ℝ}
local notation "L" => logFactor N

local notation "f₀" => N * logFactor N
set_option maxHeartbeats 540000
local notation "a₀" => area N R H m
variable (s : Scale N R H)

open NR15.Flag.Aux
theorem dispatch {F : Type} {π : NR15.Flag.Aux.Table F} {T : ℝ}
    (s : Scale N R H) (u₁ : 1 ≤ b) (a : n ≤ N) (y₀ : d ≤ R)
    (x : NR15.Flag.Aux.width π ≤ N*b) (z : NR15.Flag.Aux.height π ≤ R*b)
    (h₀ : ((N*R*b:ℕ):ℝ) ≤ T) : Boat.Fare n d π T := by
  have w₀ : N ≤ N*R*b := (Nat.le_mul_of_pos_right _ s.rp).trans (Nat.le_mul_of_pos_right _ u₁)
  have w₁ : R ≤ N*R*b := (Nat.le_mul_of_pos_left _ s.np).trans (Nat.le_mul_of_pos_right _ u₁)
  have o : NR15.Flag.Aux.height π ≤ N*R*b :=
    z.trans ((Nat.le_mul_of_pos_left _ s.np).trans (le_of_eq (mul_assoc N R b).symm))
  have e : NR15.Flag.Aux.width π ≤ N*R*b :=
    x.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ s.rp))
  have op {v : ℕ} (u : v ≤ N*R*b) : (v:ℝ) ≤ T := (Nat.cast_le.mpr u).trans h₀
  refine ⟨by simpa using op (s.np.trans w₀),op o,op (a.trans w₀),?_,op (y₀.trans w₁),op e,?_⟩
  · rw [← Nat.cast_mul]
    exact op ((Nat.mul_le_mul z a).trans (le_of_eq (by ring)))
  · rw [← Nat.cast_mul]
    exact op ((Nat.mul_le_mul y₀ x).trans (le_of_eq (by ring)))

end NR15.Gross
