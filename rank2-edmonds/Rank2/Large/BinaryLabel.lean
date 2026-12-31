import Rank2.Large.Interface
import Rank2.Large.Test
import Mathlib.Data.Fintype.EquivFin

/-! Route a run-time integer to one of the finite continuations using
ordinary threshold tests. Only a path of the decision tree is charged. -/
set_option autoImplicit false
namespace Rank2.Large.Flow
open Run
variable {K : Type} [Field K] [DecidableEq K] {u n b : ℕ}

def readBits : ℕ → ℕ → Flow Index Index ℕ
  | 0,b => ret b
  | j+1,b => test (.le (.number (b+2^j)) .arg)
      (readBits j (b+2^j)) (readBits j b)

theorem readBits_ok (h : K → ℕ) (hb : b ≤ u) (hu : u < b+2^n) :
    Holds (readBits n b) h u u u (n*3) 0 := by
  induction n generalizing b with
  | zero =>
    rw [pow_zero] at hu
    have e : b = u := by omega
    subst b
    exact ret_spec _ _ _
  | succ j ih =>
    rw [pow_succ] at hu
    rw [readBits,Nat.succ_mul]
    have ht : Tests (.le (.number (b+2^j)) .arg : Code Index Flag) h u (b+2^j ≤ u) 2 0 :=
      ⟨_,decide_eq_true_iff,⟨rfl,le_rfl,le_rfl⟩⟩
    by_cases he : b+2^j ≤ u
    · exact (test_yes (ht.yes he) (ih he (by omega))).weaken (by omega) le_rfl
    · exact (test_no (ht.no he) (ih hb (by omega))).weaken (by omega) le_rfl

end Rank2.Large.Flow
