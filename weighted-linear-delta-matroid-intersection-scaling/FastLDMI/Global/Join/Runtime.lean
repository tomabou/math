import FastLDMI.Global.Join.Machine

/-! # Absorbing the one-time dimensional initialization -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
noncomputable section

set_option synthInstance.maxSize 1800
variable {K : Type} [Field K] [DecidableEq K] {m i N D n x y r κ δ : ℕ}
    {p : Bank m i K} {v : Vouchers} {k : Prices}
    {T I W : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [DecidableEq W]
    {ε a b c d : ℝ} {G : MM.Kernels}

def allowance (D : ℕ) : ℝ := overhead D / Real.log 2

theorem allowance_nonneg (D : ℕ) : 0 ≤ allowance D :=
  div_nonneg (Nat.cast_nonneg _) log_two.le

theorem start_time (s : 0 < D) (n x y W : ℕ) (h : 0 < ε) :
    ((prepareDims D n x y).ticks + 1:ℕ) ≤ allowance D *
      (inputSize n x y:ℝ)^(5/2+ε) * Real.log (2+(W:ℝ)) := by
  have a := Nat.cast_le (α:=ℝ) |>.mpr (prepareDims_le s n x y)
  rw [Nat.cast_mul] at a
  have d : (1:ℝ) ≤ (inputSize n x y:ℝ) := by
    exact_mod_cast (show 1 ≤ inputSize n x y by unfold inputSize; omega)
  have p := Real.rpow_le_rpow_of_exponent_le d (show (1:ℝ) ≤ 5/2+ε by linarith)
  rw [Real.rpow_one] at p
  have b := Real.log_le_log (by norm_num : (0:ℝ) < 2)
    (le_add_of_nonneg_right (Nat.cast_nonneg W))
  refine a.trans ?_
  calc
    _ = allowance D * (inputSize n x y:ℝ) * Real.log 2 := by
        unfold allowance
        have := log_two
        field_simp
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left p (allowance_nonneg D))
      b log_two.le (mul_nonneg (allowance_nonneg D) (by positivity))

namespace Program

theorem terminate (P : Program) {K : Type} [Field K] {z : K → Bool} {test : ZeroOracle z}
    {J : IntegerInput n x y K}
    (run : ∃! o : LDMI.Result n x y × ℕ, Family.Exec P.family test J o.1 o.2) :
    ∃! o : LDMI.Result n x y × ℕ, P.Exec test J o.1 o.2 := by
  obtain ⟨⟨v,t⟩,e,u⟩ := run
  exact ⟨(v,(prepareDims P.degree n x y).ticks+1+t),⟨t,e,rfl⟩,by
    rintro ⟨w,k⟩ ⟨a,b,c⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (u (w,a) b)
    exact Prod.ext rfl c⟩

end Program

end
end FastLDMI.Global
