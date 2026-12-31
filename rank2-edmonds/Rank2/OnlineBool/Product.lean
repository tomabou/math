import Rank2.OnlineBool.Execute
import Rank2.OnlineMatrix.Rate
import Rank2.Auto.Emit
import Rank2.UniformMM.Verified

/-! Boolean matrix product over an auxiliary prime selected by
trial division, with a fixed matrix multiplication configuration. -/
set_option autoImplicit false
namespace Rank2.OnlineBool
open Online Internal.BoolMM
variable (B : UniformMM.Config) (m : ℕ) {s : ℝ} {c C : ℕ}

noncomputable def arithmetic :=
  direct (Online.Ordinal.product B (1+m) (Fin m) (Fin m) (Fin m))

noncomputable def multiply : Product m := exactCode (arithmetic B m)

def arithmeticEC : EC (arithmetic B m) 4096 64 := by
  emit_ec [@Online.Ordinal.mul]

def productEC (hc : 4096 ≤ c) : EC (multiply B m) c 64 :=
  (kernel (arithmeticEC B m) (by decide)).mono hc le_rfl

theorem available (hb : UniformMM.Solves B C 1 1 1 s) (hs : 2 ≤ s) :
    ∃ w, Valid (multiply B m) w ∧
      (w:ℝ) ≤ (200+4*(3*C+99:ℝ))*((1+m:ℕ):ℝ)^s := by
  let p := (modulus m).val
  obtain ⟨hp,ht,hu⟩ := modulus_ok m
  let _ : Fact p.Prime := ⟨hp⟩
  have hh : Fintype.card (Fin m) ≤ 1+m := by simp
  have hn : Fintype.card (Fin m) ≤ MM.side (1+m) 1 := by
    rw [MM.side,Real.rpow_one,Nat.ceil_natCast]
    exact hh
  obtain ⟨w,hq,hw⟩ := Online.Ordinal.product_speed hb (Nat.lt_of_succ_le (Nat.le_add_right 1 m))
    hs hh hh hn hh
  have hm : m < p := (Nat.lt_add_of_pos_left (by decide : 0 < 1)).trans ht
  refine ⟨_,execute_ok hm hq,?_⟩
  have hx : Internal.Finite.price p + 4 * cost m w ≤ 200 * (1+m)^2 + 4*w := by
    unfold p Internal.Finite.price cost
    nlinarith
  apply (Nat.cast_le (α := ℝ) |>.mpr hx).trans
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_mul,add_mul,mul_assoc (4:ℝ)]
  norm_num only [Nat.cast_ofNat]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.le_add_right 1 m)
      simpa using hs) (by norm_num))
    (mul_le_mul_of_nonneg_left hw (by norm_num))

end Rank2.OnlineBool

