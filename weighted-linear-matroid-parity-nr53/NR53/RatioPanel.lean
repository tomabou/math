import NR53.RatioDense

/-! Bounding scalar initialization and row copies in a selected rectangular product budget. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.WideChoice
open Finset Elim Oblong
variable {F : Type} [Field F] [DecidableEq F] {s δ : ℝ} {I : Type*}
  {n m k t w r : ℕ} {T : I → ℝ}

theorem panel (p : 0 < n) (v : n ≤ t) (h : 2 ≤ s) :
    (n:ℝ) ≤ tariff s n t ∧ (t:ℝ) ≤ tariff s n t ∧ (n:ℝ)*t ≤ tariff s n t :=
  box p (p.trans_le v) h le_rfl le_rfl

theorem line (s : ℝ) (t : ℕ) : tariff s 1 t = (t:ℝ) := by
  have h : plain 1 t := by
    rw [plain,one_mul]
    exact Nat.pow_le_pow_left (old ..) _
  rw [shorter (by decide) h,wideTime,Nat.cast_one,Real.one_rpow,one_mul]

theorem unit_mono (a : n ≤ m) (h : 2 ≤ s) : tariff s n t ≤ tariff s m t :=
  increase h a le_rfl

theorem up (s : ℝ) (h : 2 ≤ s) (a : n ≤ 2*m) (b : t ≤ 2*w) :
    tariff s n t ≤ (2:ℝ)^(s+1)*tariff s m w := by
  simpa only [Nat.cast_ofNat] using grow (by decide : 0 < 2) a b h

end NR53.WideChoice
