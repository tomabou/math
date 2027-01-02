import NR15.Flag.MZPay
import NR53.Digits
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Macro.Migrate

open NR53 NR15.Run Finset NR53.Postorder NR53.Wedge.Spin.Deferred.Ledger
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*}
  {T : ι → ℝ} {k l i n m t o : ℕ}
local notation "pt" => NR53.Postorder.Split.cut

def cost (N H : ℕ) := (N:ℝ)*((H:ℝ)*H+1)*(logFactor N+1:ℝ)

structure Limit (z : Seed F) (d N H : ℕ) : Prop where
  count : z.depth ≤ 10*z.width
  room : 13*(z.width+1) ≤ N
  runs : z.bands.1 + 1 ≤ H*H
  cap : d ≤ z.width
  rows : d ≤ H*H

namespace Limit
variable {z : Seed F} {N H d : ℕ} (h : Limit z d N H)
include h

theorem plain : (N:ℝ)*((H:ℝ)*H+1) ≤ cost N H :=
  le_mul_of_one_le_right (by positivity) (by simp)
theorem high : (N:ℝ) ≤ cost N H :=
  (le_mul_of_one_le_right (by positivity)
    (by exact le_add_of_nonneg_left (by positivity) : 1 ≤ (H:ℝ)*H+1)).trans h.plain
theorem width : (z.width:ℝ) ≤ cost N H :=
  le_trans (Nat.cast_le.mpr (by have := h.room;omega : z.width ≤ N)) h.high
theorem pos : 1 ≤ cost N H :=
  le_trans (Nat.one_le_cast.mpr (by have := h.room;omega : 1 ≤ N)) h.high
theorem size : (d:ℝ) ≤ cost N H := (Nat.cast_le.mpr h.cap).trans h.width
theorem area : (d:ℝ)*(z.width:ℝ) ≤ cost N H := by
  rw [mul_comm]
  refine le_trans ?_ h.plain
  exact mul_le_mul (Nat.cast_le.mpr (by have := h.room;omega))
    (by exact_mod_cast Nat.le_succ_of_le h.rows) (by positivity) (by positivity)
theorem meter : Seed.Meter z (cost N H) := by
  have a := h.room
  have b := h.count
  have d := h.runs
  have c : z.depth ≤ N := by omega
  have u : z.width + 1 ≤ N := by omega
  refine ⟨h.pos,?_,?_,?_⟩
  · change (z.bands.1+1:ℝ)*(((z.width:ℝ)+1)*(logFactor z.depth:ℝ)) ≤ _
    unfold cost
    rw [←mul_assoc,mul_comm ((z.bands.1:ℝ)+1)]
    have x : ((z.bands.1:ℝ)+1) ≤ H*(H:ℝ)+1 := by exact_mod_cast Nat.le_succ_of_le d
    exact mul_le_mul
      (mul_le_mul (by exact_mod_cast u) x (by positivity) (by positivity))
      (le_trans (Nat.cast_le.mpr (logFactor_mono c)) (by simp)) (by positivity) (by positivity)
  · refine le_trans ?_ h.plain
    have s : (z.bands.1:ℝ) ≤ H*(H:ℝ)+1 := by exact_mod_cast (by omega : z.bands.1 ≤ H*H+1)
    exact s.trans <| le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.mpr (by omega))
  · refine le_trans ?_ h.plain
    have q : z.bands.1*(2*z.width) ≤ H*H*N :=
      Nat.mul_le_mul (by omega) (by omega)
    exact_mod_cast (show 2*z.widths+z.depth ≤ N*(H*H+1) by
      unfold Seed.widths
      rw [show 2*(z.bands.1*z.width) = z.bands.1*(2*z.width) from by ring,
        mul_add,mul_one,mul_comm N (H*H)]
      omega)

end Limit
end NR15.Flag.Macro.Migrate
