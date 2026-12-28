import GMP.Outer.Scales
import GMP.Near.Catalog.Extent

/-!
# Scalar parameters of a near partition

The jump base is a power of two. Its thirty-sixth power covers
the whole contraction tree. The sampling period uses its fourth
power, as in the list construction.
-/

namespace GMP.Near.Scale

def jump (n : ℕ) := 2^(Time.width (Time.width n)/32+1)
def period (n b : ℕ) := b^120*jump n^4
def chip (n : ℕ) := Time.width n/8+1

theorem jump_two (n : ℕ) : 2 ≤ jump n :=
  Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ _+1 from Nat.succ_pos _)

theorem jump_pos (n : ℕ) : 0 < jump n := (by decide : 0 < 2).trans_le (jump_two _)

theorem jump_ge (n : ℕ) : 2*Time.width n ≤ jump n^32 := by
  unfold jump
  rw [← pow_mul]
  exact (Nat.le_pow_clog (by decide : 1 < 2) _).trans
    (Nat.pow_le_pow_right (by decide) (by unfold Time.width; omega))

theorem fits (n : ℕ) : Cluster.Rake.rounds n ≤ jump n^36 := by
  change 8*(Time.width n+1) ≤ jump n^(32+4)
  rw [pow_add]
  have keystone : 1 ≤ jump n^32 := Nat.one_le_pow _ _ (jump_pos n)
  have value := jump_ge n
  refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (jump_two n) 4))
  norm_num
  omega

theorem top {n : ℕ} (hn : 0 < n) : 2^Time.width n ≤ 4*n := by
  have h : 2^(Time.width n).pred < 2*n :=
    Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (by omega)
  refine (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show Time.width n ≤ (Time.width n).pred+1 by rw [Nat.pred_eq_sub_one]; omega)).trans ?_
  rw [pow_succ]
  omega

theorem jump_le {n : ℕ} (hn : 0 < n) : jump n^32 ≤ 2^34*Time.width n := by
  unfold jump
  rw [← pow_mul]
  have b := Nat.mul_le_mul_right (2^32) (top (Time.width_pos hn))
  refine le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show _ ≤ Time.width (Time.width n)+32 by omega)) ?_
  rw [pow_add]
  norm_num at b ⊢
  omega

theorem period_pos (n : ℕ) {b : ℕ} (hb : 0 < b) : 0 < period n b :=
  Nat.mul_pos (pow_pos hb _) (pow_pos (jump_pos _) _)

theorem chips (n c : ℕ) : (2*n)^c ≤ 2^(chip n * (8*c)) := by
  have hw : Time.width n ≤ chip n*8 := by unfold chip; omega
  have bound := (Nat.le_pow_clog (by decide : 1 < 2) (2*n)).trans
    (Nat.pow_le_pow_right (by decide) hw)
  rw [← Nat.mul_assoc,pow_mul]
  exact Nat.pow_le_pow_left bound _

end GMP.Near.Scale
