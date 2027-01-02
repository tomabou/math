import Mathlib.Algebra.Group.Units.Basic
import NR15.Tier.YaChain
import Mathlib.Algebra.Group.Commute.Basic
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Filtered
open Classical
variable {T : Type*} [Monoid T]
  {u v : ℕ → T} {A B : ℕ → Prop} {R : ℕ → ℕ → Prop} {k l m n : ℕ}



theorem commute {v : T} (p : ∀ k < m, A k → Commute v (u k)) :
    Commute v (chain u A m) := by
  induction m with
  | zero => exact Commute.one_right _
  | succ m ih =>
    have a := ih (fun _ h => p _ (Nat.lt_succ_of_lt h))
    by_cases b : A m
    · rw [taken b]; exact a.mul_right (p _ (Nat.lt_succ_self _) b)
    rw [skipped b]; exact a

theorem split (u : ℕ → T) (A : ℕ → Prop)
    (p : ∀ k < m, A k → ∀ l < k, ¬A l → Commute (u k) (u l)) :
    chain u (fun _ => True) m = chain u A m * chain u (fun k => ¬A k) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [taken (A:=fun _ => True) trivial,ih (fun _ h => p _ (Nat.lt_succ_of_lt h))]
    by_cases b : A m
    · have h := commute (A:=fun l => ¬A l) (p m (Nat.lt_succ_self _) b)
      rw [taken b,skipped (A:=fun i => ¬A i) (not_not.mpr b),mul_assoc,mul_assoc,h.eq]
    rw [skipped b,taken (A:=fun i => ¬A i) b,mul_assoc]

theorem unit (h : ∀ k < m, A k → IsUnit (u k)) : IsUnit (chain u A m) := by
  induction m with
  | zero => exact isUnit_one
  | succ m ih =>
    have b := ih (fun _ g => h _ (Nat.lt_succ_of_lt g))
    by_cases y : A m
    · rw [taken y];exact b.mul (h _ (Nat.lt_succ_self _) y)
    rw [skipped y];exact b

end NR15.Filtered
