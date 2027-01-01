import FastLDMI.Global.Finder.Arm

/-! # A bounded counter for an ordered inherited arm along one heavy chain -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

namespace Shadow
open Heavy
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {k h p i j : V} {s : Slots V} {B : Matrix V V K} {f : V → K}
    {q r : V → ℤ} {l : ℤ} {n b γ L : ℕ} {v : Axis V}
    {E X A D T : Matrix V V K} {φ η : V → K} {t : V → ℤ}
    {u : Record V K} {m : Heavy.Machine V K}

/-- The prices are compared to the current price of the inherited label.
The new hub is charged separately when it lands exactly on this price. -/
def rung (x : ℤ) := if x < 0 then 0 else if x = 0 then 1 else (2:ℕ)

def level (x y : ℤ) :=
  2*(rung x + rung y) + (if x = 0 then (0:ℕ) else 1)

theorem bounded (x y : ℤ) : level x y ≤ 9 := by
  unfold level rung
  split_ifs <;> omega

variable {x y z w a : ℤ}

theorem stepped (p : y < z) :
    rung y ≤ rung z ∧ (y ≤ 0 ∧ 0 ≤ z → rung y < rung z) := by
  unfold rung
  split_ifs <;> omega

theorem swap_left (p : x < z) (y : ℤ) :
    level x y ≤ level z y ∧ (x ≤ 0 ∧ 0 ≤ z → level x y < level z y) := by
  have := stepped p
  unfold level
  split_ifs <;> omega

theorem swap_right (p : y < z) (x : ℤ) :
    level x y ≤ level z x ∧
    (x = 0 ∨ (y ≤ 0 ∧ 0 ≤ z) → level x y < level z x) := by
  have := stepped p
  unfold level
  split_ifs <;> omega

theorem change_level (p : 0 < l)
    (d : (a = x ∧ w = y) ∨ (a = y ∧ w = x)) :
    level x y ≤ level (a+2*l) w ∧
    (x = 0 ∨ (a ≤ 0 ∧ 0 ≤ a+2*l) → level x y < level (a+2*l) w) := by
  rcases d with ⟨v,g⟩|⟨v,g⟩ <;> rw [v,g]
  · obtain ⟨b,c⟩ := swap_left (show x < x+2*l by omega) y
    exact ⟨b, fun v => c (by omega)⟩
  exact swap_right (by omega) x

end Shadow

end
end FastLDMI.Global.Finder
