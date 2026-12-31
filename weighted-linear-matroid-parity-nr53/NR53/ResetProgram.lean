import NR53.ResetPay
import NR53.ResetFull

/-! Separate the raw linear scan from the rectangular products after the dictionary has been projected. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restart
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff

section
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {σ : ℝ}
open Postorder.Split Contacts.Remap
variable {δ : ℝ} {x : Shrink F} {t : TaggedIn F} {s₀ : Table}

theorem page_mono {n d k : ℕ} (h : 2 ≤ σ)
    (u : x.rows ≤ d) (v : x.width ≤ n) (w : s₀.1 ≤ k) :
    Contacts.Remap.bill σ (Runs.fold x.order s₀) ≤
      ((logFactor (2*(n+(d+k+1)))+1:ℕ):ℝ)*WideChoice.tariff σ (d+k+1) (n+(d+k+1)) := by
  have a : x.rows+s₀.1+1 ≤ d+k+1 := Nat.succ_le_succ (Nat.add_le_add u w)
  have b := Nat.add_le_add v a
  change ((logFactor (2*(x.width+(x.rows+s₀.1+1)))+1:ℕ):ℝ) *
    WideChoice.tariff σ (x.rows+s₀.1+1) (x.width+(x.rows+s₀.1+1)) ≤ _
  apply mul_le_mul _ _ _ _
  · exact Nat.cast_le.mpr (Nat.succ_le_succ (logFactor_mono (Nat.mul_le_mul_left _ b)))
  · exact WideChoice.increase h a b
  · exact WideChoice.nonneg ..
  · positivity

end

end NR53.Branched.Restart
