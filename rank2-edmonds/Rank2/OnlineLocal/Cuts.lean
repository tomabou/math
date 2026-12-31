import Rank2.Online.Address
import Mathlib.Data.Nat.Log

/-! Small immutable dictionaries used in the control state. Empty
dictionaries need no scan of the ambient range. The sequence of branch
thresholds is obtained solely by additions and comparisons. -/
set_option autoImplicit false

namespace Rank2.OnlineLocal.Sparse

def levels (n : ℕ) := Nat.log 2 (n+1) + 1

theorem fits (n : ℕ) : n < 2^(levels n) :=
  (Nat.lt_succ_self _).trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)

theorem levels_mono {n m : ℕ} (h : n ≤ m) : levels n ≤ levels m :=
  Nat.succ_le_succ (Nat.log_mono_right (Nat.succ_le_succ h))

/-- The list used in proofs, in decreasing order. -/
def cuts : ℕ → List ℕ
  | 0 => []
  | h+1 => 2^h :: cuts h

def fill (n : ℕ) : ℕ → ℕ → List ℕ → Run (List ℕ)
  | 0,_,l => .step l 6
  | f+1,u,l =>
    if n+1 < u then .step l 10 else
    let r := fill n f (u+u) (u::l)
    ⟨r.val, r.work+18, r.peak⟩

def thresholds (n : ℕ) := fill n (n+2) 1 []

theorem fill_ok (n f h : ℕ) (hh : h ≤ levels n) (hf : levels n ≤ h+f) :
    let t := fill n f (2^h) (cuts h)
    t.val = cuts (levels n) ∧ t.work ≤ 18*(levels n-h+1) ∧ t.peak = 0 := by
  induction f generalizing h with
  | zero =>
    have he : h = levels n := by omega
    simp [fill,Run.step,he]
  | succ f ih =>
    rw [fill]
    by_cases he : h = levels n
    · have hp : n+1 < 2^h := by
        rw [he]
        exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
      simp only [hp, ↓reduceIte]
      simp [Run.step,he]
    have hu : h ≤ Nat.log 2 (n+1) := by unfold levels at *;omega
    have hd : 2^h ≤ n+1 := (Nat.pow_le_pow_right (by decide) hu).trans
      (Nat.pow_log_le_self _ (by omega))
    have ht := ih (h+1) (by omega) (by omega)
    rw [cuts,pow_succ, Nat.mul_two] at ht
    simp only [ite_eq_right (not_lt_of_ge hd)]
    exact ⟨ht.1,by have := ht.2.1; omega,ht.2.2⟩

theorem thresholds_ok (n : ℕ) :
    (thresholds n).val = cuts (levels n) ∧
    (thresholds n).work ≤ 18*(levels n+1) ∧ (thresholds n).peak = 0 := by
  have h := Nat.log_le_self 2 (n+1)
  have ht := fill_ok n (n+2) 0 (by omega) (by unfold levels;omega)
  simpa only [thresholds,cuts,pow_zero,Nat.sub_zero] using ht

end Rank2.OnlineLocal.Sparse
