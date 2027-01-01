import FastLDMI.Platter.Choice

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Platter
open Global Global.Finder Polar Bundle Arms Arbor Scaling Small
noncomputable section
set_option synthInstance.maxSize 1800
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P : Input V K} {L : Matrix V V K} {x : Bed V K}
    {m : V → V} {h i j : V} {H : Finset V}
    {N M R γ b c t n f : ℕ} {ε : ℝ}
open Numeric.Dispatch Global.Finder.Plate LDMI.Check
variable {w g a₀ : ℕ} {useTies : Bool}

def eighth (N : ℕ) := root (root (root N))
def discount (N c : ℕ) := 1+c/Plate.slack N

theorem discount_pos (N c : ℕ) : 0 < discount N c := Nat.add_pos_left one_pos _

theorem slack_le (N : ℕ) : Plate.slack N ≤ 2*eighth N := by
  have a : 0 < eighth N := root_pos _
  have z : Plate.slack N ^ 2 ≤ 4*eighth N := root_sq a
  nlinarith

theorem descend (N c : ℕ) : eighth N + c ≤ 3 * eighth N * discount N c := by
  have h : c ≤ Plate.slack N * discount N c := by
    have a : 0 < Plate.slack N := root_pos _
    unfold discount
    rw [mul_add,mul_one]
    exact by have := Nat.div_add_mod c (Plate.slack N); have := Nat.mod_lt c a;omega
  have z := h.trans (Nat.mul_le_mul_right _ (slack_le N))
  nlinarith only [z,Nat.mul_le_mul_left (eighth N) (show 1 ≤ discount N c from discount_pos ..)]

theorem eighth_mono (u : b ≤ N) : eighth b ≤ eighth N := by
  have m (a b : ℕ) (t : a ≤ b) : root a ≤ root b :=
    Nat.succ_le_succ (Nat.sqrt_le_sqrt t)
  exact m _ _ (m _ _ (m _ _ u))

theorem root_product (s : narrow useTies N g b) (p : 0 < b) :
    root (b+1) * eighth N ≤ 48*root N := by
  let r := root N
  let u := root r
  let v := root u
  have b₀ : b+1 ≤ 2*(r*u) := by have : b ≤ r*u := s.size; omega
  have v₀ : r*u ≤ u^2 * v^2 := Nat.mul_le_mul (coverRoot r) (coverRoot u)
  have t : root (b+1) ≤ 3*u*v := by
    apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2 ≠ 0)).mp
    apply (root_sq (Nat.succ_pos b)).trans
    rw [mul_pow,mul_pow,mul_assoc,show (3:ℕ)^2 = 9 by decide]
    omega
  calc
    _ ≤ 3*u*v*v := Nat.mul_le_mul_right _ t
    _ = 3*u*v^2 := by ring
    _ ≤ 3*u*(4*u) := Nat.mul_le_mul_left _ (root_sq (root_pos r))
    _ = 12*u^2 := by ring
    _ ≤ 12*(4*r) := Nat.mul_le_mul_left _ (root_sq (root_pos N))
    _ = _ := by unfold r; ring

theorem narrow.term (s : narrow useTies N g b) (p : 0 < b) (u : b+1 ≤ N)
    (c : ℕ) :
    root (b+1)*(eighth (b+1)+c) ≤ 144*root N*discount N c := by
  calc
    _ ≤ root (b+1)*(3*eighth N*discount N c) :=
      Nat.mul_le_mul_left _ ((Nat.add_le_add_right (eighth_mono u) _).trans (descend N c))
    _ = 3*(root (b+1)*eighth N)*discount N c := by ring
    _ ≤ 3*(48*root N)*discount N c :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (root_product s p))
    _ = _ := by ring

end
end FastLDMI.Platter
