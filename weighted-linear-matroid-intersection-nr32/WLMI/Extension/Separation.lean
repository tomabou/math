import WLMI.Extension.OrbitCode

/-!
# Discard the three exceptional bases for binary rational digits

Each exceptional base belongs to every subfield. Thus replacing these
bases by two leaves the success event used in the finite-characteristic
argument unchanged. No characteristic or representation test is needed.
-/
noncomputable section
namespace WLMI.Uniform
open Model Model.Build
variable {K : Type} [Field K]

def nudge (x : K) : K := by
  classical
  exact if x * (x-1) * (x+1) = 0 then 2 else x

theorem nudge_outside {x : K} {S : Subfield K} (h : x ∉ S) : nudge x = x := by
  unfold nudge
  split
  · next he =>
    simp only [mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg] at he
    rcases he with (rfl|rfl)|rfl <;> simp at h
  · rfl

theorem rational_nudge (x : ℚ) :
    nudge x ≠ 0 ∧ nudge x ≠ 1 ∧ nudge x ≠ -1 := by
  unfold nudge
  split
  · norm_num
  · next h =>
    simpa [mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg,and_assoc] using h

def nudgeCode [DecidableEq K] : Build K (@nudge K _) 90 := by
  apply Build.limit
  · apply (Build.cond (p:=fun x : K => x * (x-1) * (x+1) = 0)
        (isZero (kmul (kmul (atom .copy) (ksub (atom .copy) (atom .kone)))
          (kadd (atom .copy) (atom .kone))))
        (kadd (atom .kone) (atom .kone)) (atom .copy)).equal
    intro x
    simp only [nudge,one_add_one_eq_two]
    split_ifs <;> rfl
  · norm_num

end WLMI.Uniform
