import SEDC.ChartDegree
import WeightedEdmonds.Valuation.Rank
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/-!
# Counting squarefree products of the common model

The number of parameters grows as a polynomial of degree six. The same
orbit bound as in the weighted search, evaluated at rank parameter four,
therefore leaves enough room for a squarefree dependence. The estimate
is uniform in the block size.
-/

noncomputable section
set_option autoImplicit false

namespace SEDC.Chart

open Weighted.Capacity (orbit choose_upper)

/-- The extra coordinate is the scalar used for homogeneous rescaling. -/
theorem card_param (t : ℕ) :
    Fintype.card (Param t) =
      t*t + (t+1)*((t+1)*((t*t+1)*(t*t+1))) + 1 := by
  simp only [Param, IJ, Four, Outer, Inner, Fintype.card_option, Fintype.card_prod,
    Fintype.card_sum, Fintype.card_fin]

private theorem input_power (p b a : ℕ) (h : 3 ≤ a) (hs : p + b ≤ a^6) :
    p + b * (a^8 + 1) ≤ a^15 := by
  have ha : 1 ≤ a := by omega
  have hp : 1 ≤ a^8 := Nat.one_le_pow _ _ ha
  calc
    _ ≤ (p + b) * (a^8 + 1) := by
      rw [Nat.add_mul]
      exact Nat.add_le_add (Nat.le_mul_of_pos_right p (Nat.succ_pos _)) le_rfl
    _ ≤ a^6 * (a^8 * a) := Nat.mul_le_mul hs (by
      have ht := Nat.mul_le_mul_left (a^8) (show 2 ≤ a by omega)
      omega)
    _ = _ := by rw [← Nat.pow_succ, ← Nat.pow_add]

private theorem count_aux (p b a : ℕ) (h : 3 ≤ a) (hs : p + b ≤ a^6) (hp : 15*p ≤ a^7) :
    (p + b * (a^8 + 1)).choose (b * (a^8 + 1)) < 2 ^ (a^8 + 1) := by
  rw [← Nat.choose_symm_add]
  apply (choose_upper _ _).trans_lt
  calc
    _ ≤ (a^15)^p := Nat.pow_le_pow_left (input_power p b a h hs) _
    _ ≤ ((2^a)^15)^p :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _) _
    _ = 2^(a*(15*p)) := by rw [← Nat.pow_mul, ← Nat.pow_mul]
    _ < _ := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_of_le
      ((Nat.mul_le_mul_left a hp).trans_eq Nat.pow_succ'.symm))

/-- There are more squarefree products than coefficient constraints. -/
theorem count (t : ℕ) :
    (Fintype.card (Param t) + response t * (orbit 4 t + 1)).choose
      (response t * (orbit 4 t + 1)) < 2^(orbit 4 t + 1) := by
  apply count_aux _ _ (3 + t*4) (by omega)
  · rw [card_param, response]
    ring_nf
    omega
  · rw [card_param]
    ring_nf
    omega

/-- One fixed arity suffices for the initial family of equations. -/
theorem arity_fit : orbit 4 128 + 1 ≤ 2^128 := by decide

end SEDC.Chart

end
